import LadderLocal
import LadderDegree

namespace CubicTrap.Alternating
open SharpRepair PosaExchange
open scoped Classical
variable {α : Type}

private def paired (mate : α → α) : Sym2 α → Prop :=
  Sym2.lift ⟨fun x y => mate x = y ∨ mate y = x, fun _ _ => propext or_comm⟩

/-- Number of undirected edges of the matching used by the path ordering. -/
noncomputable def matchCount (mate : α → α) (p : List α) : ℕ := by
  classical exact (edges p).countP (paired mate)

theorem matchCount_reverse (mate : α → α) (p : List α) :
    matchCount mate p.reverse = matchCount mate p := by
  unfold matchCount
  rw [reverse_edges]

theorem matchCount_le_length (mate : α → α) (p : List α) :
    matchCount mate p ≤ p.length := by
  classical
  have h := Multiset.countP_le_card (paired mate) (edges p)
  rw [edges_card] at h
  exact h.trans (Nat.sub_le ..)

private theorem paired_iff (mate : α → α) (hi : Function.Involutive mate) (x y : α) :
    paired mate s(x,y) ↔ mate x = y := by
  change mate x = y ∨ mate y = x ↔ mate x = y
  refine ⟨fun h => h.elim id (fun hy => ?_),Or.inl⟩
  rw [←hy, hi]

private theorem count_one (mate : α → α) (hi : Function.Involutive mate) (x y : α) :
    (by classical exact Multiset.countP (paired mate) ({s(x,y)} : Multiset (Sym2 α))) =
      (if mate x = y then 1 else 0) := by
  classical
  change Multiset.countP (paired mate) (s(x,y) ::ₘ 0) = _
  rw [Multiset.countP_cons]
  simp only [Multiset.countP_zero,zero_add,paired_iff mate hi]

private theorem count_first (mate : α → α) (hi : Function.Involutive mate)
    (x y : α) (t : List α) :
    matchCount mate (x::y::t) = (if mate x = y then 1 else 0) + matchCount mate (y::t) := by
  classical
  unfold matchCount
  rw [edges,Multiset.countP_add,count_one mate hi]

/-- Matching edges on a simple path use pairwise disjoint vertex pairs. -/
theorem matchCount_double_le (mate : α → α) (hi : Function.Involutive mate) :
    ∀ p : List α, p.Nodup → 2*matchCount mate p ≤ p.length
  | [], _ => by simp [matchCount,edges]
  | [x], _ => by simp [matchCount,edges]
  | x::y::t, nd => by
    rw [count_first mate hi]
    have tail := (List.nodup_cons.mp nd).2
    by_cases he : mate x = y
    · simp only [he,if_true]
      have next : matchCount mate (y::t) = matchCount mate t := by
        cases t with
        | nil => simp [matchCount,edges]
        | cons z zs =>
          rw [count_first mate hi]
          have hy : mate y = x := he ▸ hi x
          have hx : x ≠ z := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
          simp [hy,hx]
      rw [next]
      have bound := matchCount_double_le mate hi t (List.nodup_cons.mp tail).2
      simp only [List.length_cons]; omega
    · simp only [he,if_false,zero_add]
      have bound := matchCount_double_le mate hi (y::t) tail
      simp only [List.length_cons] at *; omega

/-- If the replaced and the inserted edge are both outside the matching,
the number of matching edges stays unchanged. -/
theorem matchCount_neutral (mate : α → α) (hi : Function.Involutive mate)
    {p q : List α} {k z y : α} (balance : edges p + {s(k,z)} = edges q + {s(k,y)})
    (hz : mate k ≠ z) (hy : mate k ≠ y) : matchCount mate q = matchCount mate p := by
  classical
  have h := congrArg (Multiset.countP (paired mate)) balance
  simp only [Multiset.countP_add, count_one mate hi, hz, hy, if_false,add_zero] at h
  exact h.symm

/-- Replacing an outside edge by a matching edge increases the count by one. -/
theorem matchCount_gain (mate : α → α) (hi : Function.Involutive mate)
    {p q : List α} {k z y : α} (balance : edges p + {s(k,z)} = edges q + {s(k,y)})
    (hz : mate k = z) (hy : mate k ≠ y) : matchCount mate q = matchCount mate p + 1 := by
  classical
  have h := congrArg (Multiset.countP (paired mate)) balance
  simp only [Multiset.countP_add, count_one mate hi, hz, if_true] at h
  simp only [hz] at hy
  simpa only [hy,if_false,add_zero] using h.symm
end CubicTrap.Alternating
