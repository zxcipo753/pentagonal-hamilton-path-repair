import HaarLocal
import HaarDistance
import HaarGirth
import ColourBound
import OriginalDrops

namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape HoleSubdivision.HoleGraph
variable {p : ℕ} [Fact p.Prime]

/-- A prescribed path in the pentagonal Haar truncation is repairable by
rotations alone if its rooted, block-changing rotations use at most two
colours out to radius 5p+2. The root is used only to test the hypothesis. -/
theorem two_colour_repair (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {s : List (Vertex p)} (nd : s.Nodup) (lg : s.Chain' (graph r).Adj)
    (sup : ∀ v,v∈s ↔ v≠h) {i j : Fin 5} (ne : i≠j)
    (pal : RootPaletteWithin (frame r) s i j (5*p+2)) :
    RotationExposure (adj r) s h := by
  by_contra fail
  have len := path_long r h sup
  have nonempty : s≠[] := by rintro rfl; simp at len
  obtain ⟨z,lz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr nonempty)
  have visit (b : Block p) : ∃ m≤5*p, ∃ q w, RightRun (adj r) (mate r) 0 m s q ∧
      q.getLast?=some w ∧ w.1=b := by
    obtain ⟨n,bound,route⟩ := two_port_distance r ord ne z.1 b
    obtain ⟨m,mb,q,w,run,last,dst⟩ := root_palette_lift (frame r) (simple_ports r ord)
      nd lg len (no_root_growth sup fail) pal lz route (by omega)
    exact ⟨m,by omega,q,w,run,last,dst⟩
  have localPal {m q} (bound : m≤5*p) (run : RightRun (adj r) (mate r) 0 m s q) :
      RootPaletteWithin (frame r) q i j 2 := by
    intro k u t x y short extra
    exact pal (m+k) u t x y (by omega) (run.append extra)
  obtain ⟨m,mb,q,w,run,last,dst⟩ := visit h.1
  have rt := (rooted_run run).reach
  have pm := reach_perm rt
  have far := hole_palette r ord h (pm.nodup_iff.mpr nd) (reach_path (frame r).symm lg rt)
    (fun v => pm.mem_iff.trans (sup v)) (localPal mb run) last dst (fun hit => fail (hit.prepend rt))
  obtain ⟨k,kb,t,y,more,tail,atMate⟩ := visit (mate r h).1
  have st := (rooted_run more).reach
  have tm := reach_perm st
  have near := neighbour_palette r ord h (tm.nodup_iff.mpr nd) (reach_path (frame r).symm lg st)
    (fun v => tm.mem_iff.trans (sup v)) (localPal kb more) tail atMate (fun hit => fail (hit.prepend st))
  exact (show ∀ a i j : Fin 5, ((a+2=i ∨ a+2=j) ∧ (a+3=i ∨ a+3=j)) →
    ((a+1=i ∨ a+1=j) ∨ (a+4=i ∨ a+4=j)) → False by decide) h.2 i j far near

/-- Every specified pair of colours is escaped by an actual fixed-root
rotation sequence of length at most 5p+2 if a rotation-only repair fails. -/
theorem third_colour_certificate (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {s : List (Vertex p)} (nd : s.Nodup) (lg : s.Chain' (graph r).Adj)
    (sup : ∀ v,v∈s ↔ v≠h) {i j : Fin 5} (ne : i≠j)
    (fail : ¬RotationExposure (adj r) s h) :
    ∃ m q t z w, m+1≤5*p+2 ∧ RightRun (adj r) (mate r) 0 m s q ∧ t∈rightMoves (adj r) q ∧
      q.getLast?=some z ∧ t.getLast?=some w ∧ z.1≠w.1 ∧
      w.1≠cross r z.1 i ∧ w.1≠cross r z.1 j := by
  classical
  have no : ¬RootPaletteWithin (frame r) s i j (5*p+2) :=
    fun pal => fail (two_colour_repair r ord h nd lg sup ne pal)
  unfold RootPaletteWithin at no
  push_neg at no
  obtain ⟨m,q,t,z,w,lt,run,mv,lz,lw,chg,a,b⟩ := no
  exact ⟨m,q,t,z,w,by omega,run,mv,lz,lw,chg,a,b⟩

/-- For an initially unexposed path, the purely rotational component of its
suppressed ordering itself contains an ordering omitting a marked edge. -/
theorem two_colour_drops_mark (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {s : List (Vertex p)} (nd : s.Nodup) (lg : s.Chain' (graph r).Adj)
    (sup : ∀ v,v∈s ↔ v≠h) {i j : Fin 5} (ne : i≠j)
    (pal : RootPaletteWithin (frame r) s i j (5*p+2))
    {x z : Vertex p} (fx : s.head?=some x) (lz : s.getLast?=some z)
    (front : ¬(graph r).Adj h x) (back : ¬(graph r).Adj h z) :
    Drops (core (graph r) h) (mark (graph r) h) (suppressedOrder (graph r) h s) := by
  apply (original_rotation_marks (graph r) h (cubic r) (egirth_five r ord).ge nd lg sup fx lz front back).mp
  exact exposure_hamilton (graph r) h (fun _ _ => Iff.rfl) nd lg sup (two_colour_repair r ord h nd lg sup ne pal)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.two_colour_repair
#print axioms CubicTrap.HaarPentagon.third_colour_certificate
#print axioms CubicTrap.HaarPentagon.two_colour_drops_mark
