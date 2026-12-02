import Entry
import Propagation

/-! One two-edge exchange with rotations on both sides completes the hard family. -/

namespace CubicTrap.Alternating
open TwoExchange SharpRepair Posa PosaExchange

/-- A spanning ordering obtained by prepending the missing vertex. -/
def Spans {m : ℕ} (v : V m) (p : List (V m)) : Prop :=
  (v :: p).Nodup ∧ (v :: p).Chain' (fun x y => adj x y = true) ∧
    ∀ x : V m, x ∈ v :: p

/-- Seven rotations, one simultaneous exchange of budget two, and thirteen
fixed rotations followed by six per corridor period produce a Hamilton path. -/
theorem alternating_completion (t : ℕ) : ∃ r q f : List (V (modulus t)),
    Rotations adj 7 (TwoExchange.witness t) r ∧ r.Perm q ∧ AtMost 2 r q ∧
    q.Chain' (fun x y => adj x y = true) ∧ Rotations adj (13+6*t) q f ∧
    f.head? = some (stripHead t) ∧ Spans (hole t) f := by
  obtain ⟨r,before,same,exchange,qchain⟩ := opening_counted t
  obtain ⟨M,entry⟩ := entry_ready t
  obtain ⟨M',advance⟩ := propagate t [stripHead t] M
  have routed := entry.trans advance
  let f := stripHead t :: M'
  have post : Rotations adj (13+6*t) (afterOpen t) f := routed
  have perm : f.Perm (TwoExchange.witness t) :=
    (reach_perm post.reach).trans (same.symm.trans (reach_perm before.reach))
  obtain ⟨nodup,_,support⟩ := strip_witness t
  have mem (x : V (modulus t)) : x ∈ f ↔ x ≠ hole t := perm.mem_iff.trans (support x)
  refine ⟨r,afterOpen t,f,before,same,exchange,qchain,post,rfl,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => (mem _).mp h rfl,perm.nodup_iff.mpr nodup⟩
  · apply List.chain'_cons'.mpr
    refine ⟨?_,reach_path (fun _ _ h => adj_symm h) qchain post.reach⟩
    intro a ha
    change some (stripHead t) = some a at ha
    exact (Option.some.inj ha) ▸ stripHead_adj t
  · intro x
    by_cases h : x = hole t
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr ((mem x).mpr h))

end CubicTrap.Alternating

#print axioms CubicTrap.Alternating.opening_counted
#print axioms CubicTrap.Alternating.entry_ready
#print axioms CubicTrap.Alternating.propagate
#print axioms CubicTrap.Alternating.alternating_completion
