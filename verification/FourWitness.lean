import ConsecutiveSharp

namespace CubicTrap.HaarPentagon.FourWitness
open Posa PosaExchange Alternating SharpRepair PentagonFactor
private abbrev r : ZMod 11 := 4
abbrev h : Vertex 11 := ((false,0),1)
abbrev b : Vertex 11 := ((true,4),3)

/-- Reflect ports about 1, transporting the order-five parameter from 3 to 4. -/
private def reflect (v : Vertex 11) : Vertex 11 := ((v.1.1,5*v.1.2),2-v.2)
def three := Consecutive.Sharp110.path.map reflect
def four := (three.take 94).reverse ++ three.drop 94
def finalPath := (three.take 4).reverse ++ three.drop 4

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem order_five : orderOf r=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem valid : four.Nodup ∧ four.Chain' (graph r).Adj ∧ (∀v,v∈four ↔ v≠h) := by
  constructor
  · decide
  constructor
  · change four.Chain' (fun u v => adj r u v=true)
    decide
  · decide

theorem endpoints : four.head?=some ((false,6),4) ∧ four.getLast?=some ((true,1),4) := by decide

/-- The four colours occur initially; the sole edge of colour 3 is the
far edge at the mate block. The other far colour is absent globally. -/
theorem colours : (∀i : Fin 5, (∃v : Vertex 11,v.2=i ∧ Uses four v (mate r v)) ↔ i≠4) ∧
    Uses four b (mate r b) ∧
    (∀v : Vertex 11, v.2=3 → Uses four v (mate r v) → s(v,mate r v)=s(b,mate r b)) := by
  constructor
  · have allowed : ∀v : Vertex 11,s(v,mate r v)∈edges four → v.2≠4 := by decide
    intro i
    constructor
    · rintro ⟨v,rfl,ed⟩
      exact allowed v ed
    · intro ne
      fin_cases i
      · exact ⟨((true,1),0),rfl,show s(_,_)∈edges four by decide⟩
      · exact ⟨((true,0),1),rfl,show s(_,_)∈edges four by decide⟩
      · exact ⟨((false,7),2),rfl,show s(_,_)∈edges four by decide⟩
      · exact ⟨b,rfl,show s(_,_)∈edges four by decide⟩
      · exact (ne rfl).elim
  constructor
  · change s(b,mate r b)∈edges four
    decide
  · change ∀v : Vertex 11,v.2=3 → s(v,mate r v)∈edges four → _
    decide

theorem drop_far : Rotations (adj r) 1 four three ∧
    (∀i : Fin 5, (∃v : Vertex 11,v.2=i ∧ Uses three v (mate r v)) ↔ i=0 ∨ i=1 ∨ i=2) ∧
    ¬Uses three b (mate r b) := by
  constructor
  · have mv : three.reverse∈rightMoves (adj r) four.reverse := by decide
    exact (List.reverse_reverse three) ▸ Rotations.left .start mv
  constructor
  · have allowed : ∀v : Vertex 11,s(v,mate r v)∈edges three → v.2=0 ∨ v.2=1 ∨ v.2=2 := by decide
    intro i
    constructor
    · rintro ⟨v,rfl,ed⟩
      exact allowed v ed
    · rintro (rfl|rfl|rfl)
      · exact ⟨((true,1),0),rfl,show s(_,_)∈edges three by decide⟩
      · exact ⟨((true,0),1),rfl,show s(_,_)∈edges three by decide⟩
      · exact ⟨((false,7),2),rfl,show s(_,_)∈edges three by decide⟩
  · change s(b,mate r b)∉edges three
    decide

theorem expose : Rotations (adj r) 2 four finalPath ∧ IsEnd finalPath (mate r h) ∧ (graph r).Adj (mate r h) h := by
  have mv : finalPath.reverse∈rightMoves (adj r) three.reverse := by decide
  have turn : Rotations (adj r) 1 three finalPath := (List.reverse_reverse finalPath) ▸ Rotations.left .start mv
  exact ⟨drop_far.1.trans turn,.inl (by decide),by decide⟩

private def noHit (P : List (Vertex 11)) : Bool :=
  !(P.head?.any (fun z => adj r z h) || P.getLast?.any (fun z => adj r z h))

private theorem noHit_spec {Q : List (Vertex 11)} (no : noHit Q=true) :
    ∀z,IsEnd Q z → ¬(graph r).Adj z h := by
  intro z en edge
  have eb : adj r z h=true := edge
  rcases en with hd|tl
  · simp [noHit,hd,eb] at no
  · simp [noHit,tl,eb] at no

private theorem all_steps : (rightMoves (adj r) four).all noHit=true ∧
    (rightMoves (adj r) four.reverse).all (fun p => noHit p.reverse)=true := by decide

/-- Neither initial endpoint nor any endpoint after a single two-ended
rotation can expose the hole. The two-rotation bound above is attained. -/
theorem no_short {n : ℕ} {Q : List (Vertex 11)} (short : n<2) (steps : Rotations (adj r) n four Q) :
    ∀z,IsEnd Q z → ¬(graph r).Adj z h := by
  cases n with
  | zero =>
    cases steps
    exact noHit_spec (by decide)
  | succ n =>
    have eqv : n=0 := by omega
    subst n
    cases steps with
    | right init mv =>
      cases init
      exact noHit_spec (List.all_eq_true.mp all_steps.1 _ mv)
    | left init mv =>
      cases init
      exact noHit_spec (List.all_eq_true.mp all_steps.2 _ mv)

end CubicTrap.HaarPentagon.FourWitness
#print axioms CubicTrap.HaarPentagon.FourWitness.valid
#print axioms CubicTrap.HaarPentagon.FourWitness.colours
#print axioms CubicTrap.HaarPentagon.FourWitness.drop_far
#print axioms CubicTrap.HaarPentagon.FourWitness.expose
#print axioms CubicTrap.HaarPentagon.FourWitness.no_short
