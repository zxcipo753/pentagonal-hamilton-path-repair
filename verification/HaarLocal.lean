import PaletteEnd
import MateHolePorts
import MateEnds

namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ}

abbrev ringAt (r : ZMod p) (h : Vertex p) := frameRim (frame r) h

theorem ringAt_val (r : ZMod p) (h : Vertex p) (k : Fin 5) :
    (ringAt r h).f k=(h.1,h.2+k) := rfl

theorem ringAt_zero (r : ZMod p) (h : Vertex p) : (ringAt r h).f 0=h := by
  simp [ringAt_val]

theorem coord_in_ring (r : ZMod p) {h x : Vertex p} (row : x.1=h.1) :
    ∃ i : Fin 5,x=(ringAt r h).f i := by
  refine ⟨x.2-h.2,?_⟩
  rw [ringAt_val]
  exact Prod.ext row (by rw [add_comm,sub_add_cancel])

theorem path_long (r : ZMod p) (h : Vertex p) {s : List (Vertex p)}
    (sup : ∀ v,v∈s ↔ v≠h) : 2≤s.length := by
  let B := ringAt r h
  have distinct {i j : Fin 5} (w : i≠j) : B.f i≠B.f j := fun eqv => w (B.f.injective eqv)
  have incl (i : Fin 5) (nz : i≠0) : B.f i∈s :=
    (sup _).mpr (fun eqv => distinct nz (eqv.trans (ringAt_zero r h).symm))
  have h1 := incl 1 (by decide)
  have h2 := incl 2 (by decide)
  cases s with
  | nil => simp at h1
  | cons x s => cases s with
    | nil => simp only [List.mem_singleton] at h1 h2
             exact (distinct (by decide : (1:Fin 5)≠2) (h1.trans h2.symm)).elim
    | cons y t => simp

/-- If a trapped rooted orbit reaches the punctured block, either the
root there already allows a two-ended repair, or its palette must
contain both ports at distance two from the missing vertex. -/
theorem hole_palette (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {s : List (Vertex p)} (nd : s.Nodup) (lg : s.Chain' (fun x y => adj r x y=true))
    (sup : ∀v,v∈s ↔ v≠h) {i j : Fin 5} (pal : RootPaletteWithin (frame r) s i j 2)
    {z : Vertex p} (last : s.getLast?=some z) (row : z.1=h.1)
    (fail : ¬RotationExposure (adj r) s h) :
    (h.2+2=i ∨ h.2+2=j) ∧ (h.2+3=i ∨ h.2+3=j) := by
  let g := frame r
  let B := ringAt r h
  have zero : B.f 0=h := ringAt_zero r h
  obtain ⟨k,rfl⟩ := coord_in_ring r row
  have root (l : Fin 5) : s.head?≠some (B.f l) := by
    intro hr
    apply fail
    rw [←zero]
    exact ends_in_puncture g B nd lg (path_long r h sup) (fun v => zero.symm ▸ sup v) hr last
  have miss : B.f 0∉s := fun m => (sup _).mp m zero
  have bad := no_root_growth sup fail
  have hit {u} (hu : s.getLast?=some u) (e : adj r u (B.f 0)=true) : False :=
    fail ⟨s,u,.start,.inr hu,zero ▸ e⟩
  fin_cases k
  · exact (miss (List.mem_of_getLast? last)).elim
  · exact (hit last ((B.adj 1 _).mpr (.inl rfl))).elim
  · exact puncture_pair g (simple_ports r ord) B nd lg last (root 1) miss bad pal
  · have eqv := puncture_pair g (simple_ports r ord) (rimMirror B) nd lg last (root 4) miss bad pal
    exact ⟨eqv.2,eqv.1⟩
  · exact (hit last ((B.adj 4 _).mpr (.inr (.inl rfl)))).elim

/-- When a rooted orbit reaches the block across the missing matching edge,
a two-colour restriction must allow one of the two colours adjacent to its
missing mate. This is disjoint from the punctured block's forced pair. -/
theorem neighbour_palette (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {s : List (Vertex p)} (nd : s.Nodup) (lg : s.Chain' (fun x y => adj r x y=true))
    (sup : ∀v,v∈s ↔ v≠h) {i j : Fin 5} (pal : RootPaletteWithin (frame r) s i j 2)
    {z : Vertex p} (last : s.getLast?=some z) (row : z.1=(mate r h).1)
    (fail : ¬RotationExposure (adj r) s h) :
    (h.2+1=i ∨ h.2+1=j) ∨ (h.2+4=i ∨ h.2+4=j) := by
  let g := frame r
  let B := ringAt r (mate r h)
  have zero : g.mate (B.f 0)=h := (congrArg g.mate (ringAt_zero r (mate r h))).trans (g.invol h)
  have all (l : Fin 5) : B.f l∈s := (sup _).mpr (by
    intro eqv
    have rows := congrArg (fun v : Vertex p => v.1) eqv
    change (mate r h).1=h.1 at rows
    exact (cross_ne r h.1 h.2) rows)
  obtain ⟨k,rfl⟩ := coord_in_ring r row
  have root (l : Fin 5) : s.head?≠some (B.f l) := by
    intro hr
    have repair := mate_ends_expose g B nd lg (fun v => zero.symm ▸ sup v) hr last
    exact fail (zero ▸ repair)
  rcases mate_hole_exits_short g B nd lg all (fun m => (sup _).mp m zero) root ⟨k,last⟩ with grow|exits
  · exact (no_root_growth sup fail grow).elim
  obtain ⟨q,t,u,n,bound,run,cr,rfl|rfl⟩ := exits
  · exact .inl (palette_cross (simple_ports r ord) pal (by omega) run cr)
  · exact .inr (palette_cross (simple_ports r ord) pal (by omega) run cr)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.hole_palette
#print axioms CubicTrap.HaarPentagon.neighbour_palette
