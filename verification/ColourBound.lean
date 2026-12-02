import ColourWalk
import PentShort

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape

variable {α ι : Type} {e : α → α → Bool}

/-- Every block-changing step out of a state obtainable in fewer than L
rooted rotations uses one of the two nominated colours. -/
def RootPaletteWithin (g : Frame α ι e) (p : List α) (i j : Fin 5) (L : ℕ) : Prop :=
  ∀ m q t z w, m<L → RightRun e g.mate 0 m p q → t∈rightMoves e q →
    q.getLast?=some z → t.getLast?=some w → g.block z≠g.block w →
    g.block w=g.colourStep (g.block z) i ∨ g.block w=g.colourStep (g.block z) j

/-- The free endpoint can expose a vertex outside the original support
within the indicated number of fixed-root rotations. -/
def ShortGrowth (g : Frame α ι e) (p : List α) (L : ℕ) : Prop :=
  ∃ m≤L, ∃ q z x, RightRun e g.mate 0 m p q ∧ q.getLast?=some z ∧ x∉p ∧ e z x=true

private theorem lift_step (g : Frame α ι e) (simple : g.simplePorts) {i j c : Fin 5}
    (which : c=i ∨ c=j) {L k : ℕ} {p q : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y=true)) (len : 2≤p.length)
    (stuck : ¬ShortGrowth g p L) (palette : RootPaletteWithin g p i j L)
    (walk : RightRun e g.mate 0 k p q) (last : q.getLast?=some z) (room : k+5≤L) :
    ∃ s≤5, ∃ t w, RightRun e g.mate 0 s q t ∧ t.getLast?=some w ∧
      g.block w=g.colourStep (g.block z) c := by
  have path := rooted_run walk
  have perm := reach_perm path.reach
  have qn := perm.nodup_iff.mpr nd
  have ql := reach_path g.symm legal path.reach
  have qs : 2≤q.length := perm.length_eq.symm ▸ len
  obtain growth|⟨u,v,uv,one,two⟩ := two_routes_local g qn ql last qs
  · obtain ⟨a,y,x,quiet,tail,out,edge⟩ := growth
    obtain ⟨n,bound,short⟩ := quiet.short qn ql
    exact (stuck ⟨k+n,by omega,a,y,x,walk.append (short.lower (Nat.zero_le _)),tail,
      fun h => out (perm.mem_iff.mpr h),edge⟩).elim
  let Can (b : ι) := ∃ s≤5, ∃ t w, RightRun e g.mate 0 s q t ∧
    t.getLast?=some w ∧ g.block w=b
  have gather {u} (route : ∃ a t, Quiet g q a ∧ Cross g a t u) :
      g.block u=g.block z ∧ Can (g.block (g.mate u)) ∧
      (g.block (g.mate u)=g.colourStep (g.block z) i ∨
       g.block (g.mate u)=g.colourStep (g.block z) j) := by
    obtain ⟨a,t,quiet,cross⟩ := route
    obtain ⟨src,dst⟩ := cross_blocks cross
    have hb := quiet.block g ql
    rw [last] at hb
    obtain ⟨y,hy⟩ := (show ∃ y,a.getLast?=some y by
      cases h : a.getLast? with
      | none => simp [h] at src
      | some y => exact ⟨_,rfl⟩)
    obtain ⟨w,hw⟩ := (show ∃ w,t.getLast?=some w by
      cases h : t.getLast? with
      | none => simp [h] at dst
      | some w => exact ⟨_,rfl⟩)
    simp [hy,hw] at hb src dst
    obtain ⟨n,bound,short⟩ := quiet.short qn ql
    have run := short.lower (Nat.zero_le _)
    have move := palette (k+n) a t y w (by omega) (walk.append run) cross.move hy hw
      (fun eqv => g.outside u (dst.symm.trans (eqv.symm.trans src)))
    refine ⟨src.symm.trans hb.symm,⟨n+1,by omega,t,w,run.step cross.move (Nat.zero_le _),hw,dst⟩,?_⟩
    simpa only [dst,←hb] using move
  obtain ⟨ub,um,ui|uj⟩ := gather one <;> obtain ⟨vb,vm,vi|vj⟩ := gather two
  · exact (uv (simple u v (ub.trans vb.symm) (ui.trans vi.symm))).elim
  · exact which.elim (fun eqv => eqv ▸ ui ▸ um) (fun eqv => eqv ▸ vj ▸ vm)
  · exact which.elim (fun eqv => eqv ▸ vi ▸ vm) (fun eqv => eqv ▸ uj ▸ um)
  · exact (uv (simple u v (ub.trans vb.symm) (uj.trans vj.symm))).elim

/-- Each selected quotient step costs at most five actual rooted rotations.
It suffices to impose the palette constraint within the finite search depth. -/
theorem root_palette_lift_bounded (g : Frame α ι e) (simple : g.simplePorts) {i j : Fin 5}
    {L n : ℕ} {p : List α} {z : α} {b : ι} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y=true)) (len : 2≤p.length)
    (stuck : ¬ShortGrowth g p L) (palette : RootPaletteWithin g p i j L)
    (start : p.getLast?=some z) (route : ColourWalk g i j (g.block z) n b)
    (room : 5*n≤L) :
    ∃ m≤5*n, ∃ q w, RightRun e g.mate 0 m p q ∧ q.getLast?=some w ∧ g.block w=b := by
  induction route with
  | nil => exact ⟨0,by omega,p,z,.start (by omega),start,rfl⟩
  | @left n b old ih =>
    obtain ⟨k,kb,q,x,walk,tail,atB⟩ := ih (by omega)
    obtain ⟨s,sb,t,w,extra,last,target⟩ := lift_step g simple (Or.inl rfl) nd legal len stuck
      palette walk tail (by omega)
    exact ⟨k+s,by omega,t,w,walk.append extra,last,atB ▸ target⟩
  | @right n b old ih =>
    obtain ⟨k,kb,q,x,walk,tail,atB⟩ := ih (by omega)
    obtain ⟨s,sb,t,w,extra,last,target⟩ := lift_step g simple (Or.inr rfl) nd legal len stuck
      palette walk tail (by omega)
    exact ⟨k+s,by omega,t,w,walk.append extra,last,atB ▸ target⟩

/-- Global non-exposure implies the finite non-exposure hypothesis. -/
theorem root_palette_lift (g : Frame α ι e) (simple : g.simplePorts) {i j : Fin 5}
    {L n : ℕ} {p : List α} {z : α} {b : ι} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y=true)) (len : 2≤p.length)
    (stuck : ¬CanGrowRight e p) (palette : RootPaletteWithin g p i j L)
    (start : p.getLast?=some z) (route : ColourWalk g i j (g.block z) n b)
    (room : 5*n≤L) :
    ∃ m≤5*n, ∃ q w, RightRun e g.mate 0 m p q ∧ q.getLast?=some w ∧ g.block w=b :=
  root_palette_lift_bounded g simple nd legal len (by
    rintro ⟨_,_,q,w,x,run,hq,out,edge⟩
    exact stuck ⟨q,w,x,rooted_run run,hq,out,edge⟩) palette start route room

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.root_palette_lift_bounded
#print axioms CubicTrap.PentagonFactor.root_palette_lift
