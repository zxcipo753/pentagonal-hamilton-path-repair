import AdversePhaseExposure
import DenseChartGeometry

namespace CubicTrap.HaarPentagon.AllAdverse
open OriginalContact110 ElevenAtlas ElevenAtlasCoverage
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor
open private CubicTrap.HaarPentagon.natural_parameter from ElevenAdverseRepair
open private CubicTrap.HaarPentagon.vertex_code from AdverseCoordinates11
open private CubicTrap.PackedTurns.linked_sound from PackedPhysicalTurns

/-- An adjacency bitset per label and the three ordered neighbours per label. -/
def edgeTable (r : Nat) : Array Nat := Array.ofFn fun x : Fin 110 =>
  (2^(step r x 0) ||| 2^(step r x 1)) ||| 2^(step r x 2)

def nearTable (r : Nat) : Array Nat := Array.ofFn fun i : Fin 330 => step r (i.val/3) (i.val%3)
def tableEdge (T : Array Nat) (x y : Nat) := (T.getD x 0).testBit y
def tableNear (T : Array Nat) (x : Nat) (i : Fin 3) := T.getD (3*x+i.val) 110

theorem tableEdge_sound {r : Nat} (hr : r∈[3,4,5,9]) (x y : Nat) (bound : x<110)
    (ok : tableEdge (edgeTable r) x y=true) : adj (r : ZMod 11) (vtx x) (vtx y)=true := by
  apply CubicTrap.PackedTurns.linked_sound hr bound
  simp [tableEdge,edgeTable,Array.getD,bound,Nat.testBit_two_pow] at ok
  apply List.contains_iff_mem.mpr
  rcases ok with (a|b)|c
  · subst y; exact .head _
  · subst y; exact .tail _ (.head _)
  · subst y; exact .tail _ (.tail _ (.head _))

def cellTest (r k fuel : Nat) := PackedTurns.repairTest (tableEdge (edgeTable r)) (tableNear (nearTable r)) (hole r k) fuel

/-- The complete finite consumer: one Boolean checker success per actual
normalized physical order. The fuel can differ between orders. -/
def AllCells : Prop := ∀ (r k : Nat) (P : List Nat) (d : Nat),r∈[3,4,5,9] → (k=0 ∨ k=4) →
  Physical r k 5 P → P.getLast?=some d → d<110 → ∃fuel,cellTest r k fuel (PackedTurns.pair P)=true

/-- Every physical adverse path whose cells satisfy the checker admits a
pure rotation schedule ending beside the missing vertex. -/
theorem adverse_exposes_of_cells (cells : AllCells) (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃m,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true := by
  intro P nd law span
  obtain ⟨v,so,row,k,hk,atHole⟩ := adverse_local_coordinates r ord H D center far outer
  let E := localVertex r ord (D.f 0) v
  let s := localParameter r v
  let W := P.map E
  let L := W.map lab
  have ah : E h=atlasHole s k.val := by simpa [ElevenAtlas.atlasHole] using atHole
  obtain ⟨hd,A,y,T,shape⟩ := local_label_strip r ord (D.f 0) v D K R row head last nz
  have ph : Physical s.val k.val 5 L := DenseEleven.uncoloured_physical r ord (D.f 0) v P h k nd law span ah hd ⟨A,y,T,shape⟩
  have rr : s.val∈[3,4,5,9] := by simpa using CubicTrap.HaarPentagon.natural_parameter s so
  have hh : k.val=0 ∨ k.val=4 := hk.elim (fun h=>.inl (h ▸ rfl)) (fun h=>.inr (h ▸ rfl))
  obtain ⟨d,fin⟩ : ∃d,L.getLast?=some d := by
    cases l : L.getLast? with
    | some z => exact ⟨z,rfl⟩
    | none =>
      have empty : L=[] := List.getLast?_eq_none_iff.mp l
      have size := ph.size
      simp [empty] at size
  obtain ⟨fuel,ok⟩ := cells s.val k.val L d rr hh ph fin (((ph.span d).mp (List.mem_of_getLast? fin)).1)
  obtain ⟨_,lW,sW,_⟩ := local_path_data r ord (D.f 0) v P h nd law span
  have undone : L.map vtx=W := by simp [L,List.map_map,Function.comp_def,CubicTrap.HaarPentagon.vertex_code]
  have hcode : vtx (hole s.val k.val)=E h := by
    rw [←chart_hole_code s k,CubicTrap.HaarPentagon.vertex_code,ah]
  have legal : EdgeChain (adj (s.val : ZMod 11)) (L.map vtx) := by simpa [undone] using lW
  have supports (x : Vertex 11) : x∈L.map vtx ↔ x≠vtx (hole s.val k.val) := by
    rw [undone,hcode]; exact sW x
  obtain ⟨m,Q,z,trace,tip,contact⟩ := PackedTurns.repairTest_exposes (tableNear (nearTable s.val))
    (tableEdge_sound rr) ph.size (fun x hx=>((ph.span x).mp hx).1) legal supports ok
  have run : Rotations (adj s) m W Q := by simpa only [undone,ZMod.natCast_zmod_val] using trace
  have near : adj s z (E h)=true := by simpa only [hcode,ZMod.natCast_zmod_val] using contact
  obtain ⟨U,w,back⟩ := local_rotate_back r ord (D.f 0) v P h run tip near
  exact ⟨m,U,w,back⟩

theorem adverse_repairs_of_cells (cells : AllCells) (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd law span
  obtain ⟨_,_,_,rot,tip,near⟩ := adverse_exposes_of_cells cells r ord H D center far outer K R head last nz nd law span
  exact eleven_endpoint_repair r h nd law span rot tip near

end CubicTrap.HaarPentagon.AllAdverse
#print axioms CubicTrap.HaarPentagon.AllAdverse.adverse_exposes_of_cells
