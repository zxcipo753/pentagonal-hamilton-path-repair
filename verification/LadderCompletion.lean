import LadderSweep

namespace CubicTrap.Alternating
open Posa PosaExchange
variable {α : Type} {e : α → α → Bool}

/-- A spanning simple path, represented by an ordered vertex list. -/
def HamiltonOrdering (e : α → α → Bool) (p : List α) : Prop :=
  p.Nodup ∧ p.Chain' (fun x y => e x y = true) ∧ ∀ x, x ∈ p

private theorem prepend_missing {p : List α} {v z : α} (nd : p.Nodup)
    (chain : p.Chain' (fun x y => e x y = true)) (supp : ∀ x, x ∈ p ↔ x ≠ v)
    (head : p.head? = some z) (edge : e v z = true) : HamiltonOrdering e (v :: p) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => (supp v).mp h rfl,nd⟩,?_,?_⟩
  · apply List.chain'_cons'.mpr
    refine ⟨?_,chain⟩
    intro a ha
    exact (Option.some.inj (head.symm.trans ha)) ▸ edge
  · intro x
    by_cases eq : x = v
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr ((supp x).mpr eq))

private theorem ordering_reverse (sym : ∀ x y, e x y = true → e y x = true)
    {p : List α} (hp : HamiltonOrdering e p) : HamiltonOrdering e p.reverse :=
  ⟨List.nodup_reverse.mpr hp.1, List.chain'_reverse.mpr (hp.2.1.imp (fun x y h => sym x y h)),
    fun x => List.mem_reverse.mpr (hp.2.2 x)⟩

/-- An exposed missing vertex completes the very ordering reached by the
rotations, by appending at the appropriate side. -/
theorem complete_at_end {p : List α} {v z : α} (sym : ∀ x y, e x y = true → e y x = true)
    (nd : p.Nodup) (chain : p.Chain' (fun x y => e x y = true))
    (supp : ∀ x, x ∈ p ↔ x ≠ v) (hend : IsEnd p z) (edge : e v z = true) :
    HamiltonOrdering e (v :: p) ∨ HamiltonOrdering e (p ++ [v]) := by
  rcases hend with head|last
  · exact .inl (prepend_missing nd chain supp head edge)
  · have rev := prepend_missing (List.nodup_reverse.mpr nd)
      (List.chain'_reverse.mpr (chain.imp (fun x y h => sym x y h)))
      (p := p.reverse) (v := v) (z := z) (by simpa using supp)
      (by simpa only [List.head?_reverse] using last) edge
    exact .inr (by simpa using ordering_reverse sym rev)

/-- Every near-spanning path in a ladder frame completes to a Hamilton path
by rotations at either end followed by a single extension. -/
theorem ladder_completion {a b : ℕ → α} {N : ℕ}
    (g : LadderFrame e a b N) (p : List α) (simple : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) (support : ∀ x, x ∈ p ↔ x ≠ a 0) :
    ∃ q, Reach e p q ∧
      (HamiltonOrdering e (a 0 :: q) ∨ HamiltonOrdering e (q ++ [a 0])) := by
  obtain ⟨q,z,hq,endz,edge⟩ := ladder_escape g p simple legal support
  have perm := reach_perm hq
  exact ⟨q,hq,complete_at_end g.symm (perm.nodup_iff.mpr simple)
    (reach_path g.symm legal hq) (fun x => perm.mem_iff.trans (support x)) endz edge⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.ladder_completion
