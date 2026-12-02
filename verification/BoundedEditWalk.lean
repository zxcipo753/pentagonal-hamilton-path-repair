import ExchangeAfter
import ArmFive

namespace CubicTrap.BoundedEditWalk
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.Alternating.split_uses CubicTrap.Alternating.peel_uses from LadderDegree
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
variable {α : Type} [DecidableEq α]

/-- At a visited vertex only the preceding and succeeding path edges can
survive. Record every other incident edge of the reference order. -/
def record (x y : α) (previous : Option α) (missing : Finset (Sym2 α)) : List α → Finset (Sym2 α)
  | [] => missing
  | z::zs =>
    let next := if previous=some z ∨ y=z then missing else insert s(x,z) missing
    record x y previous next zs

private theorem record_subset (x y : α) (p : Option α) (M F : Finset (Sym2 α)) (small : M⊆F)
    (old : List α) (hit : ∀z∈old,p≠some z → y≠z → s(x,z)∈F) : record x y p M old⊆F := by
  induction old generalizing M with
  | nil => exact small
  | cons z zs ih =>
    apply ih _ ?_ (fun a ha=>hit a (.tail _ ha))
    split
    next => exact small
    next h => exact Finset.insert_subset (hit z (.head _) (fun eqv=>h (.inl eqv)) (fun eqv=>h (.inr eqv))) small

/-- Exhaust all simple continuations while charging lost reference edges.
True means that none reaches the requested length within the edit budget. -/
def rejects (key : α→Nat) (next old : α→List α) (k : Nat) :
    Nat → Option α → α → Nat → Finset (Sym2 α) → Bool
  | 0,_,_,_,_ => false
  | n+1,p,x,seen,bad => (next x).all fun y =>
    if seen.testBit (key y) then true else
      let m := record x y p bad (old x)
      if m.card>k then true else rejects key next old k n (some x) y (seen ||| 2^(key y)) m

private theorem false_of_path (key : α→Nat) (inj : Function.Injective key) (next old : α→List α)
    {R P : List α} {k : Nat} (pm : P.Nodup) (newLegal : ∀{x y},Uses P x y → y∈next x)
    (oldLegal : ∀x y,y∈old x → Uses R x y) (cut : Multiset (Sym2 α)) (bound : cut.card≤k)
    (removed : ∀a∈edges R,a∉edges P → a∈cut) (front : List α) (x : α) (t : List α)
    (shape : P=front++x::t) (seen : Nat) (fresh : ∀z∈t,seen.testBit (key z)=false)
    (bad : Finset (Sym2 α)) (small : bad⊆cut.toFinset) :
    rejects key next old k t.length front.getLast? x seen bad=false := by
  induction t generalizing front x seen bad with
  | nil => rfl
  | cons y t ih =>
    apply Bool.eq_false_iff.mpr
    intro all
    have read : Uses P x y := shape ▸ CubicTrap.PentagonFactor.prefix_uses front
      ((CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inl ⟨rfl,rfl⟩)))
    have pick := List.all_eq_true.mp all y (newLegal read)
    let M := record x y front.getLast? bad (old x)
    have sub : M⊆cut.toFinset := by
      apply record_subset _ _ _ _ _ small
      intro z hz prev following
      apply Multiset.mem_toFinset.mpr
      apply removed _ (oldLegal x z hz)
      intro used
      have loc := (CubicTrap.Alternating.split_uses front (y::t) x z (shape ▸ pm)).mp (shape ▸ used)
      rcases loc with left|right
      · exact prev left
      · exact following (Option.some.inj right)
    have within : M.card≤k := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans bound)
    have ny : y∉t := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp (shape ▸ pm)).2.1).2).1
    have unvisited (z : α) (hz : z∈t) : (seen ||| 2^(key y)).testBit (key z)=false := by
      have diff : key y≠key z := fun same=>ny ((inj same).symm ▸ hz)
      simp [Nat.testBit_two_pow,diff,fresh z (.tail _ hz)]
    have subshape : P=(front++[x])++y::t := by simp [shape]
    have no := ih (front++[x]) y subshape _ unvisited M sub
    simp only [List.getLast?_concat] at no
    have freshY := fresh y (.head _)
    change (if seen.testBit (key y) then true else if M.card>k then true else
      rejects key next old k t.length (some x) y (seen ||| 2^(key y)) M)=true at pick
    simp [freshY,not_lt.mpr within,no] at pick

theorem budget_impossible (key : α→Nat) (inj : Function.Injective key) (next old : α→List α)
    {R P : List α} {k n : Nat} {x : α} (pm : P.Nodup) (newLegal : ∀{u v},Uses P u v → v∈next u)
    (oldLegal : ∀u v,v∈old u → Uses R u v) (first : P.head?=some x) (len : P.length=n+1)
    (done_ : rejects key next old k n none x (2^(key x)) ∅=true) : ¬AtMost k R P := by
  rintro ⟨shared,cut,added,oldP,newP,cap,_⟩
  obtain ⟨t,form⟩ := List.head?_eq_some_iff.mp first
  have tlen : t.length=n := by simpa [form] using len
  have fresh (z : α) (hz : z∈t) : (2^(key x)).testBit (key z)=false := by
    have diff : key x≠key z := fun eqv=>(List.nodup_cons.mp (form ▸ pm)).1 ((inj eqv).symm ▸ hz)
    simp [Nat.testBit_two_pow,diff]
  have cut_all (a : Sym2 α) (oldMem : a∈edges R) (absent : a∉edges P) : a∈cut :=
    ((Multiset.mem_add.mp (oldP ▸ oldMem)).resolve_left (fun h=>absent (newP ▸ Multiset.mem_add.mpr (.inl h))))
  have fail := false_of_path key inj next old pm newLegal oldLegal cut cap cut_all [] x t (by simpa using form)
    _ fresh ∅ (Finset.empty_subset _)
  rw [tlen] at fail
  exact Bool.false_ne_true (fail.symm.trans done_)

end CubicTrap.BoundedEditWalk
#print axioms CubicTrap.BoundedEditWalk.budget_impossible
