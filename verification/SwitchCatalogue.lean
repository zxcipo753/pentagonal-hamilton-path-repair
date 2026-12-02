import SwitchNormal
import TipCatalogue
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Permutation

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry

variable {α : Type} {e : α → α → Bool}

private theorem orient_retained {p q : List α} {r z c d : α}
    (sym : ∀ u v, e u v=true → e v u=true) (perm : p.Perm q)
    (legal : q.Chain' (fun u v => e u v=true))
    (budget : AtMost 2 p q) (two : ¬ AtMost 1 p q)
    (first : q.head?=some c) (last : q.getLast?=some d)
    (retained : IsEnd q r) (lost : ¬ IsEnd q z) :
    q ∈ RootedTargets (fun u v => e u v=true) p r z ∨
    q.reverse ∈ RootedTargets (fun u v => e u v=true) p r z := by
  rcases retained with firstRoot|lastRoot
  · exact .inl ⟨perm,legal,firstRoot,⟨d,last,fun eq => lost (.inr (eq ▸ last))⟩,budget,two⟩
  · right
    exact ⟨perm.trans (List.reverse_perm _).symm,
      List.chain'_reverse.mpr (legal.imp (fun u v => sym u v)),
      by simpa only [List.head?_reverse] using lastRoot,
      ⟨c,by simpa only [List.getLast?_reverse] using first,fun eq => lost (.inl (eq ▸ first))⟩,
      by simpa only [AtMost,reverse_edges] using budget,
      by simpa only [AtMost,reverse_edges] using two⟩

/-- From one simple path, all legal exchanges of at most two edges leaving its
two-ended rotation component have representatives in one finite set of size
at most 32. Reversal of the target identifies the two orderings. -/
theorem component_escape_catalogue [DecidableEq α]
    (sym : ∀ u v, e u v=true → e v u=true)
    (sub : Subcubic e) (ir : ∀ z, e z z=false)
    (tri : ∀ a b c, e a b=true → e b c=true → ¬e c a=true)
    (square : SquareFree (fun u v => e u v=true))
    (neighbors : α → List α) (nb : ∀ x t, t ∈ neighbors x ↔ e x t=true)
    (degree : ∀ x, (neighbors x).length ≤ 3)
    {p : List α} {a b u v : α} (nd : p.Nodup)
    (legal : p.Chain' (fun u v => e u v=true))
    (pa : p.head?=some a) (pb : p.getLast?=some b) (ab : a≠b)
    (leftEdge : s(a,u) ∈ edges p) (rightEdge : s(b,v) ∈ edges p) :
    let C := RootedTargets (fun x y => e x y=true) p a b ∪
      RootedTargets (fun x y => e x y=true) p b a
    C.Finite ∧ C.ncard ≤ 32 ∧ ∀ (q : List α) (c d : α),
      q.head?=some c → q.getLast?=some d → c≠d →
      p.Perm q → q.Chain' (fun x y => e x y=true) → AtMost 2 p q →
      (¬∃ n, UpTo e n p q) → q∈C ∨ q.reverse∈C := by
  classical
  let E := fun x y => e x y=true
  let A := RootedTargets E p a b
  let B := RootedTargets E p b a
  change (A ∪ B).Finite ∧ (A ∪ B).ncard ≤ 32 ∧ _
  have finite (r z : α) : (RootedTargets E p r z).Finite := by
    apply (p.permutations.toFinset.finite_toSet).subset
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr hq.1.symm)
  refine ⟨(finite a b).union (finite b a),?_,?_⟩
  · have sy : Symmetric E := fun {_ _} h => sym _ _ h
    have il : ∀ x, ¬E x x := fun x h => by simp [E, ir] at h
    have la := rooted_targets_le_sixteen sy il tri neighbors nb degree nd legal rightEdge
      (show endBag p={a}+{b} by simp [endBag,pa,pb])
    have lb := rooted_targets_le_sixteen sy il tri neighbors nb degree nd legal leftEdge
      (show endBag p={b}+{a} by simp [endBag,pa,pb,add_comm])
    change Nat.card A ≤ 16 at la
    change Nat.card B ≤ 16 at lb
    rw [Set.Nat.card_coe_set_eq] at la lb
    exact (Set.ncard_union_le A B).trans (Nat.add_le_add la lb)
  · intro q c d qc qd cd perm qlegal budget outside
    obtain ⟨w,⟨hp,hq⟩,uniq⟩ := component_change_keeps_one sym sub ir square nd legal qlegal
      perm budget pa pb qc qd ab cd outside
    have two : ¬AtMost 1 p q := by
      intro unit
      obtain ⟨n,_,h⟩ := unit_share sym nd perm unit qlegal hp hq
      exact outside ⟨n,h⟩
    rcases hp with oldHead|oldLast
    · have aw := Option.some.inj (pa.symm.trans oldHead)
      subst w
      have lost : ¬IsEnd q b := fun h => ab (uniq b ⟨.inr pb,h⟩).symm
      rcases orient_retained sym perm qlegal budget two qc qd hq lost with h|h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · have bw := Option.some.inj (pb.symm.trans oldLast)
      subst w
      have lost : ¬IsEnd q a := fun h => ab (uniq a ⟨.inl pa,h⟩)
      rcases orient_retained sym perm qlegal budget two qc qd hq lost with h|h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.component_escape_catalogue
