import ShieldDepartures

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- Every edge incident with a pentagon outside the rooted endpoint support
is fixed throughout the protected component, including nonmatching edges. -/
theorem shield_exterior_rigidity (g : Frame α ι e) {f a b : α} {P Q : List α}
    (law : EdgeChain e P) (run : ShieldRoot g f P Q)
    (outside : g.block a∉shieldBlocks g f P ∨ g.block b∉shieldBlocks g f P) :
    Uses P a b ↔ Uses Q a b := by
  classical
  let S := shieldBlocks g f P
  have separate {x y : α} (hx : g.block x∈S) (hy : g.block y∈S) : s(a,b)≠s(x,y) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases outside with no|no <;> contradiction
  induction run with
  | refl => exact Iff.rfl
  | @tail U V before step ih =>
    apply ih.trans
    obtain ⟨_,rfl|⟨x,z,y,old,last,adj,cut,bal⟩⟩ := right_change step.1
    · exact Iff.rfl
    by_cases same : z=y
    · rw [same] at bal
      simp only [Uses,(add_right_cancel bal : edges U=edges V)]
    have bz : g.block z∈S := ⟨U,z,before,old,rfl⟩
    have by' : g.block y∈S := ⟨V,y,before.tail step,last,rfl⟩
    have bx : g.block x∈S := by
      apply Classical.byContradiction
      intro off
      have zx := (g.adj x z).mp (g.symm _ _ adj)
      have yx := (g.adj x y).mp (uses_legal g.symm (reach_path g.symm law (ShieldRoot.ordinary before).reach) cut)
      have first := zx.resolve_right (fun rim=>off ((show g.block x=g.block z from rim.1) ▸ bz))
      have second := yx.resolve_right (fun rim=>off ((show g.block x=g.block y from rim.1) ▸ by'))
      exact same (first.trans second.symm)
    have membership := congrArg (fun w : Multiset (Sym2 α)=>s(a,b)∈w) bal
    simpa only [Multiset.mem_add,Multiset.mem_singleton,separate bx bz,separate bx by',or_false,eq_iff_iff,Uses] using membership

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.shield_exterior_rigidity
