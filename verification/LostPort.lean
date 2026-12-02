import OrderCycle
import SwitchNormal
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end
  CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private def partner (i : Port) : Port := ![0,2,1,4,3] i

private theorem saturated_rim_edges (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (B.f 0))
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i))) :
    Uses P (B.f 1) (B.f 2) ∧ Uses P (B.f 4) (B.f 3) := by
  obtain ⟨m1,m4⟩ := saturated_neighbours_internal g B nd lg tip sat
  have no (i) (hit : Uses P (B.f i) (B.f 0)) :=
    CubicTrap.PentagonFactor.impossible_end nd (B.external 0 i) (sat 0) (uses_symm hit) (.inr tip)
  constructor
  · apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) nd (uses_mem (sat 1)) m1 _).1
    intro x hit
    rcases (B.adj 1 x).mp (uses_legal g.symm lg hit) with h|h|h
    · exact (no 1 (h ▸ hit)).elim
    · exact .inl h
    · exact .inr h
  · apply (CubicTrap.PentagonFactor.forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) nd (uses_mem (sat 4)) m4 _).1
    intro x hit
    rcases (B.adj 4 x).mp (uses_legal g.symm lg hit) with h|h|h
    · exact .inl h
    · exact (no 4 (h ▸ hit)).elim
    · exact .inr h

private theorem other_end_outside (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {z : α}
    (nd : P.Nodup) (tip : P.getLast?=some (B.f 0)) (head : P.head?=some z)
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i)))
    (r₁ : Uses P (B.f 1) (B.f 2)) (r₄ : Uses P (B.f 4) (B.f 3)) : ∀i,B.f i≠z := by
  have sz : 2≤P.length := by
    cases P with
    | nil => simp at tip
    | cons v t => cases t with
      | nil => simpa [Uses,edges] using sat 0
      | cons w l => simp
  have both := CubicTrap.PentagonFactor.ends_separate nd sz head tip
  have used (i : Port) (ne : i≠0) : Uses P (B.f i) (B.f (partner i)) := by
    fin_cases i
    · exact (ne rfl).elim
    · exact r₁
    · exact uses_symm r₁
    · exact uses_symm r₄
    · exact r₄
  intro i eqv
  by_cases zero : i=0
  · exact both (zero ▸ eqv).symm
  · exact CubicTrap.PentagonFactor.impossible_end nd (B.external i _) (sat i) (used i zero)
      (.inl (head.trans (congrArg some eqv.symm)))

/-- An opposite-end loss exposes the lost port on the rim. The old end
has rotated about its external mate. Each other port keeps its match and
both original rim edges survive. -/
theorem opposite_loss (g : Frame α ι e) (B : Rim e g.mate) {P Q : List α} {j : Port}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (B.f 0))
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i)))
    (mv : Q.reverse∈rightMoves e P.reverse) (lost : ¬Uses Q (B.f j) (g.mate (B.f j))) :
    ∃z, Pivot e P.reverse z (g.mate (B.f j)) (B.f j) Q.reverse ∧
      Q.head?=some (B.f j) ∧ Q.getLast?=some (B.f 0) ∧
      (∀i,i≠j → Uses Q (B.f i) (g.mate (B.f i))) ∧
      Uses Q (B.f 1) (B.f 2) ∧ Uses Q (B.f 4) (B.f 3) := by
  have ne : P≠[] := by rintro rfl; simp at tip
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨x,y,pv⟩ := move_data (by simpa using hz : P.reverse.getLast?=some z) (g.loopless z) mv
  obtain ⟨one,four⟩ := saturated_rim_edges g B nd lg tip sat
  have out := other_end_outside g B nd tip hz sat one four
  have bal := pv.balance
  simp only [reverse_edges] at bal
  have keep {a b : α} (use : Uses P a b) : Uses Q a b ∨ s(a,b)=s(x,y) := by
    have add : s(a,b)∈edges P+{s(x,z)} := Multiset.mem_add.mpr (.inl use)
    rw [bal] at add
    simpa [Uses,Multiset.mem_add] using add
  have eqv := (keep (sat j)).resolve_left lost
  rcases Sym2.eq_iff.mp eqv with ⟨xj,yj⟩|⟨yj,xj⟩
  · subst x; subst y
    have h := (B.adj j z).mp (g.symm _ _ pv.2.1)
    rcases h with h|h|h
    · exact (out _ h.symm).elim
    · exact (out _ h.symm).elim
    · have ee : edges P=edges Q := by simpa [h] using bal
      exact (lost (show s(B.f j,g.mate (B.f j))∈edges Q from ee ▸ sat j)).elim
  · subst x; subst y
    have surv (u v : Port) (old : Uses P (B.f u) (B.f v)) : Uses Q (B.f u) (B.f v) := by
      apply (keep old).resolve_right
      intro same
      rcases Sym2.eq_iff.mp same with ⟨h,_⟩|⟨_,h⟩
      · exact B.external j u h.symm
      · exact B.external j v h.symm
    refine ⟨z,pv,by simpa using pv.last,?_,?_,surv _ _ one,surv _ _ four⟩
    · simpa using (right_change mv).1.symm.trans (by simpa using tip : P.reverse.head?=some (B.f 0))
    · intro i ij
      apply (keep (sat i)).resolve_right
      intro same
      rcases Sym2.eq_iff.mp same with ⟨h,_⟩|⟨h,_⟩
      · exact B.external j i h.symm
      · exact ij (B.f.injective h)

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.opposite_loss
