import PhysicalPaletteNormalization
import InterpretedPortRows
import TerminalGrowth

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow PentagonFactor.TileCertificate Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : Nat} [Fact p.Prime] {r : ZMod p} {H D : Rim (adj r) (mate r)} {i : Fin 5} {R : List (Vertex p)}

/-- At 25 occupied blocks, the extremal exterior order forces an actual
rooted rotation of the suffix exposing the hole or an exterior spoke.
The verification permits arbitrary vertex sequences in the six corridors. -/
theorem physical_rank_six_escape (M : Physical25 r H D i R) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (far : i=2 ∨ i=3)
    (hole : mate r (H.f 0)∉D.f 4::R) (mark : mate r (H.f i)∉D.f 4::R) :
    UsableGrowth (frame r) (H.f i) (D.f 4::R) := by
  obtain ⟨N,norm,iso,origin,entry,exitF,palette⟩ := physical_palette_normalization M ord exc far
  have near (n) (h : N.v n∈Set.range N.b) :
      norm (N.d n)=norm (N.d (n-1))+1 ∨ norm (N.d n)=norm (N.d (n-1))-1 := by
    obtain h|h := (iso _ _).mpr (N.near n h)
    · exact .inl h
    · exact .inr (by rw [h];simp)
  obtain ⟨t,w,sites,valid,ev,od,s,t₁,a,b,c,d,encoded⟩ := certified_port_layout r ord exc N.b N.binj N.c N.ring
    N.v N.vinj N.d N.spine N.off N.visits N.endSite norm palette entry exitF near
  let l : Layout := ⟨w,fun k=>norm (N.d (visitSite t k-1)),fun k=>norm (N.d (visitSite t k))⟩
  change passes l=true at valid
  change encode ev od s t₁ a b c d=l at encoded
  let h:=w.symm 0
  have lastSite := (physical_visit_order N.v N.vinj N.b t w sites N.endSite).1
  let site := physicalSite N.b norm
  have tiles (k) : (rimWord l k).map site=N.Y (visitSite t k) := interpreted_port_rows N norm iso t w sites k
  obtain ⟨word,single,flatten⟩ := corridor_expansion l t h w.injective (w.apply_symm_apply 0) lastSite N.Y site tiles
  obtain ⟨script,cert⟩ := encoded_exit_script ev od s t₁ a b c d (encoded.symm ▸ valid)
  have legal (u z) (allowed : chord u z=true) : adj r (site u) (site z)=true :=
    (Bool.and_eq_true_iff.mp (physical_chords (H.f i) N.b N.c N.ring norm iso palette
      (shield_mate_off_ring N) u z allowed)).1
  obtain ⟨Q,z,run,tip,done1⟩ := accepted_exit (encoded ▸ cert) word site single (adj r) legal
  rw [flatten] at run
  exact checked_terminal_growth N norm l far origin palette
    (fun k=>⟨visitSite t k,sites k,rfl,rfl⟩) hole mark run tip done1

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.physical_rank_six_escape
