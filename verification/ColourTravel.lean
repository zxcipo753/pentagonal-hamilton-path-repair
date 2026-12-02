import PentCore

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating

variable {α ι : Type} {e : α → α → Bool}

/-- The neighbouring block at the port with the indicated cyclic coordinate. -/
def Frame.colourStep (g : Frame α ι e) (b : ι) (i : Fin 5) : ι :=
  g.block (g.mate (g.coord.symm (b,i)))

/-- All actual crossings anywhere in this fixed-root rotation component
use the two indicated directions at their source. -/
def RootPalette (g : Frame α ι e) (p : List α) (i j : Fin 5) : Prop :=
  ∀ q t z w, Rooted e p q → t ∈ rightMoves e q →
    q.getLast? = some z → t.getLast? = some w → g.block z ≠ g.block w →
    g.block w = g.colourStep (g.block z) i ∨ g.block w = g.colourStep (g.block z) j

/-- The two port permutations act transitively on the blocks: every nonempty
set closed under both steps contains every block. -/
def PairSpans (g : Frame α ι e) (i j : Fin 5) : Prop :=
  ∀ S : Set ι, S.Nonempty → (∀ b∈S, g.colourStep b i ∈ S ∧ g.colourStep b j ∈ S) →
    ∀ b, b∈S

/-- If the exposed-vertex alternative fails, the two-exit theorem forces
a two-colour rooted orbit to visit every block of a spanning colour pair. -/
theorem root_palette_spans (g : Frame α ι e) (simple : g.simplePorts) {i j : Fin 5}
    (spans : PairSpans g i j) {p : List α} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y=true)) (length : 2≤p.length)
    (stuck : ¬CanGrowRight e p) (palette : RootPalette g p i j) :
    ∀ b, b∈g.tipBlocks p := by
  have active : p≠[] := by rintro rfl; simp at length
  obtain ⟨z,lz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr active)
  apply spans (g.tipBlocks p) ⟨g.block z,p,z,.refl,lz,rfl⟩
  rintro b ⟨q,x,path,hx,rfl⟩
  have perm := reach_perm path.reach
  have qn := perm.nodup_iff.mpr nd
  have ql := reach_path g.symm legal path.reach
  have qs : 2≤q.length := perm.length_eq.symm ▸ length
  have locked : ¬CanGrowRight e q := by
    rintro ⟨t,v,w,walk,tail,out,edge⟩
    exact stuck ⟨t,v,w,path.trans walk,tail,fun m => out (perm.mem_iff.mpr m),edge⟩
  obtain ⟨u,v,uv,one,two⟩ := two_routes g qn ql hx qs locked
  have gather {u} (route : ∃ a t, Quiet g q a ∧ Cross g a t u) :
      g.block u=g.block x ∧ g.block (g.mate u)∈g.tipBlocks p ∧
      (g.block (g.mate u)=g.colourStep (g.block x) i ∨
       g.block (g.mate u)=g.colourStep (g.block x) j) := by
    obtain ⟨a,t,quiet,cross⟩ := route
    obtain ⟨src,dst⟩ := cross_blocks cross
    have hb := quiet.block g ql
    rw [hx] at hb
    obtain ⟨y,hy⟩ := (show ∃ y, a.getLast?=some y by
      cases h : a.getLast? with
      | none => simp [h] at src
      | some y => exact ⟨_,rfl⟩)
    obtain ⟨w,hw⟩ := (show ∃ w, t.getLast?=some w by
      cases h : t.getLast? with
      | none => simp [h] at dst
      | some w => exact ⟨_,rfl⟩)
    simp [hy,hw] at hb src dst
    have apart : g.block y≠g.block w := fun eqv => g.outside u
      (dst.symm.trans (eqv.symm.trans src))
    have move := palette a t y w (path.trans quiet.root) cross.move hy hw apart
    exact ⟨src.symm.trans hb.symm,⟨t,w,(path.trans quiet.root).tail cross.move,hw,dst⟩,
      by simpa only [dst,←hb] using move⟩
  obtain ⟨ub,um,ui|uj⟩ := gather one <;> obtain ⟨vb,vm,vi|vj⟩ := gather two
  · exact (uv (simple u v (ub.trans vb.symm) (ui.trans vi.symm))).elim
  · exact ⟨ui ▸ um,vj ▸ vm⟩
  · exact ⟨vi ▸ vm,uj ▸ um⟩
  · exact (uv (simple u v (ub.trans vb.symm) (uj.trans vj.symm))).elim

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.root_palette_spans
