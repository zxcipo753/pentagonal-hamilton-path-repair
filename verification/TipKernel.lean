import SwitchedCycleReroot

namespace CubicTrap.PentagonFactor.TileCertificate
open Posa PosaExchange PentEscape
variable {α : Type} {e : α → α → Bool}

/-- Each token names a whole physical list, traversed in one of its two orders. -/
abbrev Token := Nat × Bool

def opposite (x : Token) : Token := (x.1,!x.2)

def unfoldToken (word : Nat → List α) (x : Token) : List α :=
  if x.2 then (word x.1).reverse else word x.1

def expand (word : Nat → List α) (q : List Token) : List α :=
  q.flatMap (unfoldToken word)

private theorem expand_turn (word : Nat → List α) (q : List Token) :
    expand word (q.reverse.map opposite)=(expand word q).reverse := by
  induction q with
  | nil => simp [expand]
  | cons x xs ih =>
    have one : unfoldToken word (opposite x)=(unfoldToken word x).reverse := by
      rcases x with ⟨a,u⟩
      cases u <;> simp [opposite,unfoldToken]
    simpa [expand,List.reverse_cons,List.reverse_append,one] using
      congrArg ((unfoldToken word x).reverse ++ ·) ih

/-- A step stores an index in the token list. The endpoint and pivot
must both be singleton sites. The intervening lists may have any lengths. -/
def turn (edge : Nat → Nat → Bool) (q : List Token) (index : Nat) : Option (List Token) := do
  let z ← q.getLast?
  let x::s := q.drop index | none
  if z.1<30 && x.1<30 && edge z.1 x.1 then
    return q.take index ++ x::(s.reverse.map opposite)
  else none

def replay (edge : Nat → Nat → Bool) (q : List Token) : List Nat → Option (List Token)
  | [] => some q
  | i::is => do let v ← turn edge q i; replay edge v is

private theorem physical_tip (word : Nat → List α) (site : Nat → α)
    (single : ∀j,j<30 → word j=[site j]) {q : List Token} {t : Token}
    (tip : q.getLast?=some t) (small : t.1<30) :
    (expand word q).getLast?=some (site t.1) := by
  obtain ⟨s,rfl⟩ := List.getLast?_eq_some_iff.mp tip
  rcases t with ⟨n,flag⟩
  cases flag <;> simp [expand,unfoldToken,single _ small]

private theorem lift_turn (word : Nat → List α) (site : Nat → α)
    (single : ∀j,j<30 → word j=[site j]) (edge : Nat → Nat → Bool)
    (legal : ∀u v,edge u v=true → e (site u) (site v)=true)
    {q v : List Token} {n : Nat} (move : turn edge q n=some v) :
    expand word v∈rightMoves e (expand word q) := by
  cases tip : q.getLast? with
  | none => simp [turn,tip] at move
  | some t =>
    cases cut : q.drop n with
    | nil => simp [turn,tip,cut] at move
    | cons x s =>
      by_cases ok : t.1<30 ∧ x.1<30 ∧ edge t.1 x.1=true
      · obtain ⟨ht,hx,adj⟩ := ok
        have final : v=q.take n++x::s.reverse.map opposite := by
          simpa [turn,tip,cut,ht,hx,adj] using move.symm
        have one : unfoldToken word x=[site x.1] := by
          rcases x with ⟨a,flag⟩
          cases flag <;> simp [unfoldToken,single _ hx]
        have parts := List.take_append_drop n q
        rw [cut] at parts
        rw [rightMoves,physical_tip word site single tip ht]
        apply turnsFrom_iff.mpr
        refine ⟨expand word (q.take n),site x.1,expand word s,?_,legal _ _ adj,?_⟩
        · simpa [expand,one] using congrArg (expand word) parts.symm
        · rw [final]
          simp only [expand,List.flatMap_append,List.flatMap_cons,one,List.singleton_append]
          exact congrArg (fun w=> (q.take n).flatMap (unfoldToken word)++site x.1::w) (expand_turn word s)
      · simp only [turn,tip,cut,Option.bind_some] at move
        simp_all

/-- An accepted short certificate gives the stated actual physical tip
after precisely its prescribed rooted rotation steps. -/
theorem replay_tip (word : Nat → List α) (site : Nat → α) (single : ∀j,j<30 → word j=[site j])
    (edge : Nat → Nat → Bool) (legal : ∀u v,edge u v=true → e (site u) (site v)=true)
    (q : List Token) (is : List Nat) {v : List Token} (cert : replay edge q is=some v)
    {t : Token} (tip : v.getLast?=some t) (small : t.1<30) :
    Rooted e (expand word q) (expand word v) ∧ (expand word v).getLast?=some (site t.1) := by
  refine ⟨?_,physical_tip word site single tip small⟩
  induction is generalizing q with
  | nil =>
    have eqv : q=v := Option.some.inj cert
    exact eqv ▸ (.refl : Rooted e (expand word q) (expand word q))
  | cons k ks ih =>
    cases one : turn edge q k with
    | none => simp [replay,one] at cert
    | some y =>
      have suffix : replay edge y ks=some v := by simpa [replay,one] using cert
      exact ((.refl : Rooted e _ _).tail (lift_turn word site single edge legal one)).trans (ih y suffix)

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.replay_tip
