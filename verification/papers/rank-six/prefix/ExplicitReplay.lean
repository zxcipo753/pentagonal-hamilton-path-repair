import RotationCount
import Mathlib.Data.Multiset.UnionInter

/- A proof-carrying replay for an explicitly supplied compressed tail graph.
The graph, helper contacts, and list of virtual cells may be arbitrary. -/
namespace ExplicitReplay
open CubicTrap.SharpRepair Posa PosaExchange
abbrev Path := List Nat

structure Model where
  ring : Path
  links : List (Nat × Nat)
  sockets : List Nat
  virtuals : List Nat
  apex : Nat := 90
  gate0 : Nat := 30
  gate2 : Nat := 32
  target : Nat := 0
  deriving Repr

def Model.adj (m : Model) (x y : Nat) : Bool :=
  if x=m.apex then m.sockets.contains y else
  if y=m.apex then m.sockets.contains x else
    m.links.contains (x,y) || m.links.contains (y,x)

abbrev Valid (m : Model) (p : Path) := p.Perm m.ring ∧ p.Nodup ∧ m.apex∉p ∧
    (m.apex::p).Chain' (fun x y=>m.adj x y=true)

/-- The first edge from the helper and the exit of an anchored virtual cell
must be preserved at the unique change of two tail edges. -/
abbrev Locked (m : Model) (p q : Path) := p.head?=q.head? ∧
    (m.virtuals.contains p.head! = true → p[1]?=q[1]?)

def budget (p q : Path) : Bool :=
  let a := edges p
  let b := edges q
  let s := a ∩ b
  decide ((a-s).card≤2 ∧ (b-s).card≤2)

theorem budget_sound {p q : Path} (h : budget p q=true) : AtMost 2 p q := by
  let a := edges p
  let b := edges q
  let s := a ∩ b
  have cuts : (a-s).card≤2 ∧ (b-s).card≤2 := of_decide_eq_true h
  refine ⟨s,a-s,b-s,?_,?_,cuts.1,cuts.2⟩
  · have le : s ≤ a := Multiset.inter_le_left
    exact (add_comm _ _).trans (Multiset.sub_add_cancel le) |>.symm
  · have le : s ≤ b := Multiset.inter_le_right
    exact (add_comm _ _).trans (Multiset.sub_add_cancel le) |>.symm

inductive Action where
 | turn (pivot : Nat)
 | transfer
 | swap (i j : Nat) (switch revFirst revSecond : Bool)
 deriving Repr

def fromSegments (p : Path) (i j : Nat) (sw rv rw : Bool) : Path :=
  let a := (p.drop (i+1)).take (j-i-1)
  let b := p.drop j
  let (s,t) := if sw then (b,a) else (a,b)
  p.take (i+1) ++ (if rv then s.reverse else s) ++ (if rw then t.reverse else t)

inductive History (m : Model) (start : Path) : Bool → Path → Prop where
  | initial : History m start false start
  | rotate {b p q} : History m start b p →
      m.apex::q ∈ rightMoves m.adj (m.apex::p) → Valid m q → History m start b q
  | exchange {p q} : History m start false p → Locked m p q →
      AtMost 2 (m.apex::p) (m.apex::q) → Valid m q → History m start true q

/-- An accepted history consists of ordinary Pósa reachability, or of two
ordinary reachability phases separated by one certified two-edge exchange. -/
theorem History.protocol {m start b q} (h : History m start b q) :
    (b=false → Reach m.adj (m.apex::start) (m.apex::q)) ∧
    (b=true → ∃ s t, Reach m.adj (m.apex::start) s ∧ AtMost 2 s t ∧
       Reach m.adj t (m.apex::q)) := by
  induction h with
  | initial => exact ⟨fun _=>.start,by simp⟩
  | rotate _ move _ ih =>
    refine ⟨fun no=>.right (ih.1 no) move,?_⟩
    intro yes
    obtain ⟨s,t,before,swap,after⟩ := ih.2 yes
    exact ⟨s,t,before,swap,.right after move⟩
  | exchange _ _ swap _ ih =>
    exact ⟨by simp,fun _=>⟨_,_,ih.1 rfl,swap,.start⟩⟩

structure State (m : Model) (start : Path) where
  path : Path
  exchanged : Bool
  valid : Valid m path
  certified : History m start exchanged path

def checkedTurn {m : Model} {start : Path} (s : State m start) (q : Path) :
    Option (State m start) :=
  if h : m.apex::q ∈ rightMoves m.adj (m.apex::s.path) ∧ Valid m q then
    some ⟨q,s.exchanged,h.2,.rotate s.certified h.1 h.2⟩
  else none

def step {m : Model} {start : Path} (s : State m start) : Action → Option (State m start)
  | .turn x =>
    let j := s.path.idxOf x
    if j+2 >= s.path.length then none else
      checkedTurn s (s.path.take (j+1) ++ (s.path.drop (j+1)).reverse)
  | .transfer => checkedTurn s s.path.reverse
  | .swap i j sw rv rw =>
    if h0 : s.exchanged=false then
      if i+2>j || j>=s.path.length then none else
      let q := fromSegments s.path i j sw rv rw
      if h : Locked m s.path q ∧ budget (m.apex::s.path) (m.apex::q)=true ∧ Valid m q then
        some ⟨q,true,h.2.2,.exchange (h0 ▸ s.certified) h.1 (budget_sound h.2.1) h.2.2⟩
      else none
    else none

def Model.opening (m : Model) (second : Bool) : Path :=
  if second then m.ring.drop 2 ++ m.ring.take 2 else m.ring

def run (m : Model) (second : Bool) (ops : List Action) : Option {s : State m (m.opening second) // s.path.getLast?=some m.target} := do
  if m.ring[0]? != some m.gate0 || m.ring[2]? != some m.gate2 || m.gate0==m.gate2 then none else
  let seed := m.opening second
  if h : Valid m seed then
    let s ← ops.foldlM step (⟨seed,false,h,.initial⟩ : State m seed)
    if finish : s.path.getLast?=some m.target then return ⟨s,finish⟩ else none
  else none

/-- Each accepted record carries an actual rotation history on the supplied
graph, with at most one exchange in the original multiset edge metric. -/
theorem accepted {m second ops} (h : (run m second ops).isSome=true) :
    ∃ (b : Bool) (q : Path), History m (m.opening second) b q ∧ Valid m q ∧ q.getLast?=some m.target := by
  cases v : run m second ops with
  | none => simp [v] at h
  | some s => exact ⟨s.val.exchanged,s.val.path,s.val.certified,s.val.valid,s.property⟩

#print axioms History.protocol
#print axioms budget_sound
#print axioms accepted
def explicitDefect : Model := {
  ring := [30,31,32,33,40,41,42,15,19,18,17,16,34,5,9,8,7,6,35,25,29,28,27,26,36,10,14,13,12,11,37,20,24,23,22,21,38,3,4,0,1,2], links := [(0,1),(0,4),(1,2),(1,28),(2,3),(2,30),(3,4),(3,38),(4,8),(5,6),(5,9),(5,34),(6,7),(6,35),(7,8),(7,12),(8,9),(10,11),(10,14),(10,36),(11,12),(11,37),(12,13),(13,14),(13,17),(15,16),(15,19),(15,42),(16,17),(16,34),(17,18),(18,19),(19,22),(20,21),(20,24),(20,37),(21,22),(21,38),(22,23),(23,24),(23,27),(25,26),(25,29),(25,35),(26,27),(26,36),(27,28),(28,29),(30,31),(31,32),(31,41),(32,33),(33,40),(40,41),(41,42)],
  sockets := [9,14,18,24,29,30,32,33,34,35,36,37,38,40,42], virtuals := [33,34,35,36,37,38] }
def explicitDefectMoves : List Action := [.turn 41,.transfer,.turn 31,.turn 42,.turn 16,.swap 20 32 true false false,.turn 5,.transfer,.turn 15,.turn 22,.turn 27,.turn 1]
theorem explicitDefect_verified : (run explicitDefect true explicitDefectMoves).isSome = true := by native_decide
#print axioms explicitDefect_verified

def sparseExample : Model := {
  ring := [30,31,32,39,40,7,6,35,36,13,12,11,16,17,18,19,15,33,34,14,10,5,9,8,37,38,22,23,24,20,21,41,42,27,26,25,29,28,44,43,3,4,0,1,2], links := [(0,1),(0,4),(1,2),(1,26),(2,3),(2,30),(3,4),(3,43),(4,9),(5,6),(5,9),(5,10),(6,7),(6,35),(7,8),(7,40),(8,9),(8,37),(10,11),(10,14),(11,12),(11,16),(12,13),(13,14),(13,36),(14,34),(15,16),(15,19),(15,33),(16,17),(17,18),(18,19),(19,24),(20,21),(20,24),(20,25),(21,22),(21,41),(22,23),(22,38),(23,24),(25,26),(25,29),(26,27),(27,28),(27,42),(28,29),(28,44),(30,31),(31,32),(32,39),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44)],
  sockets := [12,17,18,23,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44], virtuals := [33,34,35,36,37,38,39,40,41,42,43,44] }
def sparseExampleMoves : List Action := [.turn 30,.transfer,.turn 31,.transfer,.turn 32,.transfer,.turn 39,.transfer,.turn 40,.turn 8,.turn 4,.turn 2,.turn 26,.turn 28,.transfer,.turn 7,.swap 5 30 true false false,.turn 1]
theorem sparseExample_verified : (run sparseExample false sparseExampleMoves).isSome = true := by native_decide
#print axioms sparseExample_verified

end ExplicitReplay
