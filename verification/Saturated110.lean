import WrongWayWitness
import AdverseExchange
import ProtectedDrop

namespace CubicTrap.HaarPentagon.Saturated110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
abbrev r : ZMod 11 := 4
abbrev V := Vertex 11
abbrev h := WrongWay110.h
abbrev f := WrongWay110.f

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- A left step reverses the indicated prefix; a right step fixes the
indicated prefix and reverses the suffix. Membership in the genuine move
relation is checked at each step. -/
private def step (p : List V) (s : Bool × Nat) : List V :=
  if s.1 then (p.take s.2).reverse ++ p.drop s.2 else p.take s.2 ++ (p.drop s.2).reverse

private def checks (p : List V) : List (Bool × Nat) → Bool
  | [] => true
  | t::ts =>
    let q := step p t
    (if t.1 then (rightMoves (adj r) p.reverse).contains q.reverse else
      (rightMoves (adj r) p).contains q) && decide (s(f,mate r f)∉edges q) && checks q ts

private theorem replay {p : List V} {ss : List (Bool × Nat)} (good : checks p ss=true) :
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f)) p (ss.foldl step p) ∧
    Rotations (adj r) ss.length p (ss.foldl step p) := by
  induction ss generalizing p with
  | nil => exact ⟨.refl,.start⟩
  | cons t ts ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨rest,more⟩ := ih good.2
    have turn : EndTurn (adj r) p (step p t) ∧ Rotations (adj r) 1 p (step p t) := by
      cases ht : t.1
      · have mv : step p t∈rightMoves (adj r) p := by simpa [ht] using good.1.1
        exact ⟨.inl mv,.right .start mv⟩
      · have mv : (step p t).reverse∈rightMoves (adj r) p.reverse := by simpa [ht] using good.1.1
        exact ⟨.inr mv,by simpa only [List.reverse_reverse] using Rotations.left (Rotations.start (p:=p)) mv⟩
    exact ⟨(Relation.ReflTransGen.single ⟨turn.1,good.1.2⟩).trans rest,
      by simpa only [List.length_cons,Nat.add_comm 1] using turn.2.trans more⟩


private def approach : List (Bool × Nat) := [(true,15),(true,106),(true,32),(true,66),(true,15),(false,23),(true,47),(false,88),(false,11),(false,27),(true,77),(false,31)]
private def vertex (n : Nat) : V :=
  ((decide (55≤n), ((n/5 : Nat) : ZMod 11)), (n : Fin 5))

def saturated : List V := ([
    90, 91, 16, 15, 19, 18, 17, 97, 98, 99, 95, 96, 21, 20, 80, 81,
    6, 5, 9, 8, 7, 87, 88, 89, 85, 86, 11, 10, 14, 84, 83, 38,
    37, 62, 63, 64, 49, 48, 47, 72, 73, 74, 70, 71, 51, 50, 54, 53,
    52, 77, 76, 75, 79, 78, 33, 32, 57, 58, 13, 12, 92, 93, 94, 24,
    23, 22, 102, 103, 104, 34, 30, 31, 106, 105, 45, 46, 66, 65, 69, 68,
    67, 42, 43, 44, 59, 55, 56, 36, 35, 39, 109, 108, 107, 27, 28, 29,
    25, 26, 101, 100, 40, 41, 61, 60, 0, 4, 3, 2, 82
  ] : List Nat).map vertex
private def C (i : Fin 5) : V := ((true,5),i)

theorem protected_approach :
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f)) WrongWay110.path saturated ∧
    Rotations (adj r) 12 WrongWay110.path saturated := by
  have eqv : approach.foldl step WrongWay110.path=saturated := by decide
  exact eqv ▸ replay (p:=WrongWay110.path) (ss:=approach) (by decide)

theorem saturated_port_data : saturated.getLast?=some (C 2) ∧
    (∀i,Uses saturated (C i) (mate r (C i))) ∧ ThroughMate (frame r) WrongWay110.B saturated ∧
    ThroughHole (frame r) WrongWay110.A saturated := by
  refine ⟨by decide,?_,?_,?_⟩
  · change ∀i, s(C i,mate r (C i))∈edges saturated
    decide
  all_goals simp only [ThroughMate, ThroughHole, MateForms.Pattern, Uses, IsEnd]
  all_goals refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> decide

/-- Reversing both exterior excursions changes exactly two rim joins. -/
def switched : List V := saturated.take 15 ++ ((saturated.drop 15).take 15).reverse ++ (saturated.drop 30).reverse
def finalOrder : List V := step switched (false,31)

theorem exact_exchange :
    edges saturated - edges switched={s(C 0,C 1)}+{s(C 4,C 3)} ∧
    edges switched - edges saturated={s(C 0,C 4)}+{s(C 1,C 2)} := by decide

theorem single_exchange_repair : saturated.Perm switched ∧ AtMost 2 saturated switched ∧
    EdgeChain (adj r) switched ∧ finalOrder∈rightMoves (adj r) switched ∧
    (∀T∈[saturated,switched,finalOrder],¬Uses T f (mate r f)) ∧
    finalOrder.getLast?=some ((false,0),2) ∧
    (finalOrder++[h]).Nodup ∧ EdgeChain (adj r) (finalOrder++[h]) ∧
    (∀v : V, v∈finalOrder++[h]) := by
  have cost : AtMost 2 saturated switched := by
    refine ⟨edges saturated ⊓ edges switched,edges saturated-edges switched,
      edges switched-edges saturated,by decide,by decide,?_,?_⟩
    · rw [exact_exchange.1]; decide
    · rw [exact_exchange.2]; decide
  exact ⟨by decide,cost,by decide,by decide,show ∀T∈[saturated,switched,finalOrder],s(f,mate r f)∉edges T by decide,
    by decide,by decide,by decide,by decide⟩

private def exposed (p : List V) : Bool :=
  p.head?.any (fun z => adj r z h) || p.getLast?.any (fun z => adj r z h)
private def safe (p : List V) : Nat → Bool
  | 0 => !exposed p
  | n+1 => !exposed p && ((rightMoves (adj r) p).all (fun t => safe t n)) &&
      ((rightMoves (adj r) p.reverse).all (fun t => safe t.reverse n))

private theorem no_hit {p : List V} (s : exposed p=false) {z : V} (ep : IsEnd p z) : adj r z h=false := by
  cases ep with
  | inl hd => simpa [exposed,hd] using (Bool.or_eq_false_iff.mp s).1
  | inr tl => simpa [exposed,tl] using (Bool.or_eq_false_iff.mp s).2

private theorem covers {n : ℕ} {p q : List V} (run : Rotations (adj r) n p q) :
    ∀k, safe p (n+k)=true → safe q k=true := by
  induction run with
  | start => simp
  | right _ mv ih =>
    intro k base
    have prev := ih (k+1) (by convert base using 2; omega)
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp prev).1).2 _ mv
  | left _ mv ih =>
    intro k base
    have prev := ih (k+1) (by convert base using 2; omega)
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp prev).2 _ mv

theorem no_two_end_shorter {n : Nat} {p : List V} (m : n<4) (run : Rotations (adj r) n saturated p)
    {z : V} (ep : IsEnd p z) : adj r z h=false := by
  have cert : safe saturated 3=true := by decide
  have res := covers run (3-n) (by simpa only [show n+(3-n)=3 by omega] using cert)
  have no : exposed p=false := by cases eqv : 3-n with
    | zero => simpa [eqv,safe] using res
    | succ k => have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (eqv ▸ res)).1).1
                cases hb : exposed p
                · rfl
                · change (!exposed p)=true at yes
                  rw [hb] at yes
                  contradiction
  exact no_hit no ep
private def finish : List (Bool × Nat) := [(true,62),(false,32),(false,94),(false,33)]

theorem four_rotations_suffice : ∃Q z, Rotations (adj r) 4 saturated Q ∧ IsEnd Q z ∧ adj r z h=true := by
  refine ⟨_,((false,0),2),(replay (p:=saturated) (ss:=finish) (by decide)).2,?_,by decide⟩
  exact .inr (by decide)
end CubicTrap.HaarPentagon.Saturated110
#print axioms CubicTrap.HaarPentagon.Saturated110.saturated_port_data
#print axioms CubicTrap.HaarPentagon.Saturated110.single_exchange_repair
#print axioms CubicTrap.HaarPentagon.Saturated110.no_two_end_shorter
#print axioms CubicTrap.HaarPentagon.Saturated110.four_rotations_suffice
