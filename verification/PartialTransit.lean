import PuncturedFull
import SwitchSimulation

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private forced_two impossible_end from PentSaturation
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
variable {α ι : Type} {e : α → α → Bool}

/-- At a four-vertex block of a trapped prefix, numbering the missing
port 0 and the moving end 2, the two proper moves cross through the
adjacent ports 2 and 3. Their changes in matching size have opposite signs. -/
theorem partial_block_transit (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 2)) (root : p.head?≠some (B.f 1))
    (missing : B.f 0 ∉ p) (stuck : ¬CanGrowRight e p) :
    ∃ gain loss : List α,
      (∃ y, Pivot e p (B.f 2) (g.mate (B.f 2)) y gain ∧
        g.block y=g.block (g.mate (B.f 2))) ∧
      Pivot e p (B.f 2) (B.f 3) (g.mate (B.f 3)) loss ∧
      matchCount g.mate gain=matchCount g.mate p+1 ∧
      matchCount g.mate p=matchCount g.mate loss+1 ∧
      ∀ t∈rightMoves e p, t=p ∨ t=gain ∨ t=loss := by
  have distinct {i j : Fin 5} (ne : i≠j) : B.f i≠B.f j := fun h => ne (B.f.injective h)
  have inside (v) (edge : e (B.f 2) v=true) : v∈p := by
    by_contra absent
    exact stuck ⟨p,B.f 2,v,.refl,last,absent,edge⟩
  have tip : IsEnd p (B.f 2) := .inr last
  have e21 : e (B.f 2) (B.f 1)=true := (B.adj ..).mpr (.inl rfl)
  have e23 : e (B.f 2) (B.f 3)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have e40 : e (B.f 4) (B.f 0)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have em : e (B.f 2) (g.mate (B.f 2))=true := (B.adj ..).mpr (.inr (.inr rfl))
  have use12 : Uses p (B.f 1) (B.f 2) := (forced_two (b:=g.mate (B.f 1)) nd
    (inside _ e21) (fun ep => ep.elim root (fun h => distinct (by decide : (1:Fin 5)≠2)
      (Option.some.inj (h.symm.trans last)))) (by
      intro x ux
      rcases (B.adj 1 x).mp (uses_legal g.symm legal ux) with h|h|h
      · exact (missing (h ▸ uses_mem_right ux)).elim
      · exact .inl h
      · exact .inr h)).1
  have skip (x) (hx : x≠B.f 1) : ¬Uses p (B.f 2) x := fun use =>
    impossible_end nd hx use (uses_symm use12) tip
  obtain ⟨y,gain,up⟩ := pivot_at last (inside _ em) (B.external 2 2) em
  have ny : g.mate (g.mate (B.f 2))≠y := by
    rw [g.invol]
    rintro rfl
    exact skip _ (B.external 2 1) (uses_symm (CubicTrap.SwitchGeometry.pivot_used up))
  have ug := matchCount_gain g.mate g.invol up.balance (g.invol _) ny
  have block := ((g.adj _ _).mp (uses_legal g.symm legal (CubicTrap.SwitchGeometry.pivot_used up))).resolve_left
    (fun h => ny h.symm)
  obtain ⟨x,loss,dn⟩ := pivot_at last (inside _ e23) (distinct (by decide : (3:Fin 5)≠2)) e23
  have ed := uses_legal g.symm legal (CubicTrap.SwitchGeometry.pivot_used dn)
  have xm : x=g.mate (B.f 3) := by
    rcases (B.adj 3 x).mp ed with h|h|h
    · exact (skip _ (distinct (by decide : (3:Fin 5)≠1)) (h ▸ uses_symm
        (CubicTrap.SwitchGeometry.pivot_used dn))).elim
    · exact (stuck ⟨loss,B.f 4,_,(.tail .refl dn.move),h ▸ dn.last,missing,e40⟩).elim
    · exact h
  subst x
  have dg := matchCount_gain g.mate g.invol (dn.inverse g.symm legal).balance rfl (B.external 3 2)
  have long : 2≤p.length := by
    cases p with
    | nil => simp at last
    | cons h t => cases t with
      | nil => simp [Uses,edges] at use12
      | cons x t => simp
  obtain ⟨a,b,ab,ap,bp,am,bm,all⟩ := proper_right_two_frame g nd legal last long inside
  have gp : gain≠p := by rintro rfl; omega
  have lp : loss≠p := by rintro rfl; omega
  have gl : gain≠loss := by rintro rfl; omega
  refine ⟨gain,loss,⟨y,up,block.1.symm⟩,dn,ug,dg,?_⟩
  intro t ht
  have gu := (all gain up.move).resolve_left gp
  have ld := (all loss dn.move).resolve_left lp
  rcases gu with rfl|rfl <;> rcases ld with rfl|rfl <;> first
    | exact (gl rfl).elim
    | exact all _ ht
    | rcases all _ ht with z|z|z; exact .inl z; exact .inr (.inr z); exact .inr (.inl z)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.partial_block_transit
