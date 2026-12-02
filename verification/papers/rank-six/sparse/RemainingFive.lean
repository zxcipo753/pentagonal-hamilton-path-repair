import Std

/-! A finite certificate for the forty rows left by the sparse-core search.
All addresses here are natural-number representatives of the two prime shores.
The predicates below express local necessary conditions on these models. -/
namespace RemainingFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Pair := Nat × Nat
structure Core where
  labels : List Pair  -- clockwise distance of the right side and external port bitmap
  sideMask : Nat
  order : List Nat
  orientations : Nat
  pairing : List Pair
  deriving Repr, DecidableEq, Inhabited

def cores : List Core := [
  ⟨[(1,12),(1,28),(2,2),(2,24),(2,24)],4,[4,2,5,3,1],26,
      [(2,23),(24,13),(12,28),(29,16),(14,8),(7,3)]⟩,
  ⟨[(2,24),(2,26),(2,24),(2,2),(1,12)],12,[4,5,3,1,2],19,
      [(2,19),(18,28),(27,13),(21,8),(9,14),(11,3)]⟩,
  ⟨[(2,26),(1,12),(2,24),(1,12),(2,2)],30,[3,5,2,4,1],26,
      [(2,12),(23,26),(22,8),(13,19),(18,9),(6,3)]⟩,
  ⟨[(2,24),(2,26),(1,12),(1,12),(2,2)],28,[2,3,4,5,1],10,
      [(2,11),(14,18),(13,17),(23,26),(22,8),(9,3)]⟩,
  ⟨[(2,26),(2,2),(1,12),(2,26),(2,2)],18,[1,5,2,4,3],20,
      [(2,6),(9,23),(26,11),(8,21),(24,18),(17,3)]⟩]

def left (j : Nat) := if j=0 then 1 else 0
def label (m : Core) (j : Nat) : Pair := ((4,12)::m.labels)[j]!
def selected (m : Core) (j c : Nat) : Bool :=
  (label m j).2.testBit c ||
  (c == left j && m.sideMask.testBit ((j+5)%6)) ||
  (c == (label m j).1 && m.sideMask.testBit j)

def rimMask (m : Core) (j : Nat) : Nat :=
  ((List.range 32).find? (fun r => (List.range 5).all fun c =>
    (selected m j c).toNat + (r.testBit c).toNat + (r.testBit ((c+4)%5)).toNat == 2)).getD 32

def localEdges (m : Core) : List Pair := (List.range 6).flatMap fun j =>
  let rim := rimMask m j
  ((List.range 5).filterMap fun c =>
    if rim.testBit c then some (5*j+c,5*j+(c+1)%5) else none) ++
    (if m.sideMask.testBit j then [(5*j+(label m j).1,5*((j+1)%6)+left ((j+1)%6))] else [])

def follow (es : List Pair) (fromVertex atVertex : Nat) (fuel : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | n+1 =>
    let next := es.filterMap fun (a,b) =>
      if a==atVertex && b != fromVertex then some b else
      if b==atVertex && a != fromVertex then some a else none
    atVertex :: (match next with
      | [y] => follow es atVertex y n
      | _ => [])

def reconstructed (m : Core) : List Pair := Id.run do
  let es := localEdges m
  let stubs := (List.range 30).filter fun v => (label m (v/5)).2.testBit (v%5)
  let mut parts : List (List Nat) := []
  for v in stubs do
    if !parts.any (fun xs => xs.contains v) then
      parts := parts ++ [follow es 30 v 31]
  let mut last := 2
  let mut result : List Pair := []
  for (i,h) in (m.order ++ [0]).zipIdx do
    let xs := parts[i]!
    let run := if i==0 || m.orientations.testBit h then xs.reverse else xs
    result := result ++ [(last,run.head!)]
    last := run.getLast!
  return result

theorem five_pairings_reconstructed : cores.all (fun m =>
    (List.range 6).all (fun j => rimMask m j < 32) && reconstructed m == m.pairing) = true := by
  decide +kernel

structure Row where
  core : Nat
  /-- Clean or exceptional (corridor, length, index, left segment, right segment). -/
  defect : Option (Nat × Nat × Nat × Bool × Bool)
  deriving DecidableEq, Inhabited, Repr

def gateRows (i : Nat) : List Row :=
  ⟨i,none⟩ :: ([3,4,5] : List Nat).flatMap fun n =>
    ((List.range (n-2)).flatMap fun j =>
      [⟨i,some (0,n,j+1,true,false)⟩, ⟨i,some (0,n,j+1,true,true)⟩])

def rows : List Row := gateRows 0 ++ gateRows 1 ++ [
  ⟨2,some (3,5,3,false,false)⟩,⟨2,some (3,5,3,false,true)⟩,
  ⟨3,some (1,5,1,false,false)⟩,⟨3,some (1,5,1,true,false)⟩] ++
  ([1,2,3] : List Nat).flatMap fun j =>
    [false,true].flatMap fun a => [false,true].filterMap fun b =>
      if j==1 && !b then none else some ⟨4,some (4,5,j,a,b)⟩

def renderRow (z : Row) : String := Id.run do
  let c := cores[z.core]!
  let head := c.labels.map fun (a,b) => toString a ++ "," ++ toString b
  let tail := [toString c.sideMask, String.join (c.order.map toString),toString c.orientations,"5"]
  let desc := match z.defect with
    | none => ["clean"]
    | some (k,n,j,l,r) => ["explicit",toString k,toString n,toString j,toString l.toNat,toString r.toNat]
  return String.intercalate " " (head++tail++desc)

def loaded : String := (include_str "../exchange/sparse-one-unrepaired.txt") ++
  (include_str "../exchange/sparse-two-unrepaired.txt")

theorem exact_raw_input : String.intercalate "\n" (rows.map renderRow) ++ "\n" = loaded := by
  decide +kernel

theorem forty_distinct_rows : rows.length=40 ∧ rows.Nodup := by decide +kernel

/-- A bit records clockwise (false) or counterclockwise (true) coordinates. -/
def signs (sgn j : Nat) := if sgn.testBit (j-1) then 4 else 1
def word (m : Core) (sgn : Nat) : List Nat := Id.run do
  let mut a := 4
  let mut acc := [4]
  for j in [1,2,3,4,5] do
    a := (a + signs sgn j * (label m j).1)%5
    acc := acc++[a]
  return acc

theorem period_three_impossible : cores.all (fun m => (List.range 32).all fun s =>
    let w := word m s
    w[5]! != 1 || w.take 3 != w.drop 3) = true := by decide +kernel

def cross (p r b c : Nat) : Nat :=
  let t := r^c % p
  if b < p then p+(b+t)%p else (b-p+p-t)%p

def visitBlocks (p r : Nat) : Nat → List Nat → List Nat
  | b, [] => [b]
  | b, c::cs => b :: visitBlocks p r (cross p r b c) cs

def ring (p r : Nat) (w : List Nat) : List Nat := visitBlocks p r 0 w

structure Candidate where
  core : Nat
  p : Nat
  r : Nat
  signBits : Nat
  positiveGate : Bool
  deriving DecidableEq, Inhabited, Repr

/-- Enumerate all nonidentity fifth roots at each of the three exceptional primes. -/
def closedCases : List Candidate := Id.run do
  let mut out := []
  for i in List.range cores.length do
    for p in [31,41,61] do
      for r in (List.range p).filter (fun r => r>1 && r^5%p==1) do
        for s in List.range 32 do
          let w := word cores[i]! s
          if w[5]! == 1 && (ring p r w).getLast! == 0 then
            out := out ++ [⟨i,p,r,s,false⟩,⟨i,p,r,s,true⟩]
  return out

def containsEdge (p r a b : Nat) : Bool :=
  (List.range 5).any fun c => cross p r a c == b

/-- Contract the compulsory F2-D-Y stretch to a stub opening at Y. Every
listed landing is now an unmarked strict-tail block. It has only two
incident exterior edges, including the gate edge when it equals Y. -/
def passes (t : Candidate) : Bool := Id.run do
  let m := cores[t.core]!
  let p := t.p
  let r := t.r
  let w := word m t.signBits
  let bs := (ring p r w).take 6
  let gate := cross p r 0 2
  let y := cross p r gate (if t.positiveGate then 4 else 0)
  let col := fun s : Nat => if s<5 then s else (w[s/5-1]!+signs t.signBits (s/5)*(s%5))%5
  let stubs := m.pairing.flatMap fun (a,b) => [a,b]
  let loc := fun s => if s==2 then y else cross p r bs[s/5]! (col s)
  let locs := stubs.map loc
  let occupied := locs.eraseDups
  if bs.eraseDups.length != 6 || occupied.any bs.contains || occupied.contains gate ||
      occupied.contains (cross p r 0 0) then return false
  -- A contact to a marked block must be at its prescribed exterior stub.
  for j in List.range 6 do
    for c in List.range 5 do
      if occupied.contains (cross p r bs[j]! c) &&
          !(stubs.any fun v => v != 2 && v/5==j && col v==c) then return false
  -- Incidences from known marks, the gate and adjacent occupied blocks.
  for b in occupied do
    if locs.count b + (occupied.filter (containsEdge p r b)).length > 2 then return false
  -- Stubs whose landings agree or are adjacent must belong to one corridor.
  for (a,b) in m.pairing do
    for s in [a,b] do
      if stubs.any (fun u => u != a && u != b &&
          (loc u == loc s || containsEdge p r (loc u) (loc s))) then return false
  return true

def residual := closedCases.filter passes

theorem closed_case_count : closedCases.length=16 := by decide +kernel
theorem one_neighbour_configuration : residual = [⟨2,31,2,12,false⟩] := by decide +kernel

/-- When there is no left auxiliary segment, the left mark and the
exceptional D3-mate block must be neighbours and hence on opposite shores. -/
def leftContactNecessary (t : Candidate) (z : Row) : Bool := Id.run do
  let some (k,_,_,hasLeft,_) := z.defect | return true
  if hasLeft || k==0 then return true
  let m := cores[t.core]!
  let b := (ring t.p t.r (word m t.signBits))[(m.pairing[k]!.1)/5]!
  let d := cross t.p t.r 0 2
  let h := cross t.p t.r d (if t.positiveGate then 3 else 1)
  return (decide (b<t.p)) != (decide (h<t.p))

theorem forty_rows_excluded :
    rows.all (fun z => !(residual.any fun t => t.core==z.core && leftContactNecessary t z)) = true := by
  rw [one_neighbour_configuration]
  decide +kernel

#print axioms five_pairings_reconstructed
#print axioms exact_raw_input
#print axioms forty_distinct_rows
#print axioms period_three_impossible
#print axioms closed_case_count
#print axioms one_neighbour_configuration
#print axioms forty_rows_excluded
end RemainingFive
