import HaarHost
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CubicTrap.HaarPentagon
variable {p : ℕ} [Fact p.Prime]
private abbrev corner (i : Fin 5) : Vertex p := ((false,0),i)

set_option maxHeartbeats 2000000 in
private theorem base_short (r : ZMod p) (ord : orderOf r=5) {b c : Vertex p}
    (ab : (graph r).Adj (corner 0) b) (bc : (graph r).Adj b c) (sep : c≠corner 0) :
    ¬(graph r).Adj c (corner 0) ∧ ∀ d, (graph r).Adj c d → d ≠ b → ¬(graph r).Adj d (corner 0) := by
  have inj {i j : Fin 5} : port r i=port r j ↔ i=j := (port_inj r ord).eq_iff
  have zd {u v : ZMod p} : 0=u-v ↔ u=v := eq_comm.trans sub_eq_zero
  rw [moves] at ab bc
  rcases ab with rfl|rfl|rfl <;> rcases bc with rfl|rfl|rfl <;>
    first | (exfalso; apply sep; solve | simp [corner,mate,up,down,cross]) | skip
  all_goals
    constructor
    · simp (config := { decide := true }) [moves,corner,up,down,mate,cross,inj,zd,sub_eq_zero]
    · intro d edge ne
      rw [moves] at edge
      rcases edge with rfl|rfl|rfl <;>
        simp (config := { decide := true }) [moves,corner,up,down,mate,cross,inj,zd,sub_eq_zero] at *

private theorem short_paths (r : ZMod p) (ord : orderOf r=5) {a b c : Vertex p}
    (ab : (graph r).Adj a b) (bc : (graph r).Adj b c) (sep : c≠a) :
    ¬(graph r).Adj c a ∧ ∀ d, (graph r).Adj c d → d≠b → ¬(graph r).Adj d a := by
  obtain ⟨f,h⟩ := vertex_transitive r ord a (corner 0)
  have near : (graph r).Adj (corner 0) (f b) := h ▸ f.map_rel_iff.mpr ab
  have diff : f c≠corner 0 := fun e => sep (f.injective (e.trans h.symm))
  obtain ⟨tr,sq⟩ := base_short r ord near (f.map_rel_iff.mpr bc) diff
  refine ⟨fun t => tr (h ▸ f.map_rel_iff.mpr t),?_⟩
  intro d edge ne da
  exact sq (f d) (f.map_rel_iff.mpr edge) (fun eqv => ne (f.injective eqv)) (h ▸ f.map_rel_iff.mpr da)

private theorem cycle_lower (r : ZMod p) (ord : orderOf r=5) {a : Vertex p}
    (w : (graph r).Walk a a) (cycle : w.IsCycle) : 5≤w.length := by
  have lo := cycle.three_le_length
  by_contra! small
  have ca : w.getVert 2 ≠ w.getVert 0 := by
    intro h
    have bad := cycle.getVert_injOn' (show 2 ≤ w.length-1 by omega) (show 0 ≤ w.length-1 by omega) h
    omega
  have ⟨tri,square⟩ := short_paths r ord (w.adj_getVert_succ (show 0 < w.length by omega))
    (w.adj_getVert_succ (show 1 < w.length by omega)) ca
  by_cases three : w.length = 3
  · apply tri
    have h := w.adj_getVert_succ (show 2 < w.length by omega)
    simpa [← three] using h
  · have four : w.length = 4 := by omega
    have db : w.getVert 3 ≠ w.getVert 1 := by
      intro h
      have bad := cycle.getVert_injOn' (show 3 ≤ w.length - 1 by omega) (show 1 ≤ w.length-1 by omega) h
      omega
    apply square (w.getVert 3) (w.adj_getVert_succ (show 2 < w.length by omega)) db
    have h := w.adj_getVert_succ (show 3 < w.length by omega)
    simpa [← four] using h

private def pentagon (r : ZMod p) : (graph r).Walk (corner 0) (corner 0) :=
  .cons (v:=corner 1) ((moves ..).mpr (.inr (.inl rfl)))
   (.cons (v:=corner 2) ((moves ..).mpr (.inr (.inl rfl)))
    (.cons (v:=corner 3) ((moves ..).mpr (.inr (.inl rfl)))
     (.cons (v:=corner 4) ((moves ..).mpr (.inr (.inl rfl)))
      (.cons ((moves ..).mpr (.inr (.inl rfl))) .nil))))

omit [Fact p.Prime] in
private theorem pentagon_cycle (r : ZMod p) : (pentagon r).IsCycle := by
  unfold pentagon
  apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
  exact ⟨.mk' (by simp [SimpleGraph.Walk.support,corner,up]),by simp [SimpleGraph.Walk.support,corner,up]⟩

theorem egirth_five (r : ZMod p) (ord : orderOf r=5) : (graph r).egirth=5 := by
  have lower : (5 : ℕ∞) ≤ (graph r).egirth :=
    SimpleGraph.le_egirth.mpr fun _ w h => by exact_mod_cast cycle_lower r ord w h
  have upper := (SimpleGraph.le_egirth.mp (le_refl (graph r).egirth)) _ _ (pentagon_cycle r)
  exact le_antisymm upper lower

theorem girth_five (r : ZMod p) (ord : orderOf r=5) : (graph r).girth=5 := by
  simp [SimpleGraph.girth,egirth_five r ord]
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.girth_five
