import DenseChartGeometry
import DenseChartCounts
import DenseElevenConditions
import DenseElevenRows

namespace CubicTrap.HaarPentagon.DenseEleven
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
open ElevenAtlas ElevenAtlasCoverage OriginalContact110
open private CubicTrap.HaarPentagon.natural_parameter from ElevenAdverseRepair

/-- The labelled coverage statement needed to transfer the physical certificate
to every admissible multiplier, hole and rotation of the outer frame. -/
def DenseCoverage : Prop := ∀ (s k : Nat) (L : List Nat) (d : Nat),
  s∈[3,4,5,9] → (k=0 ∨ k=4) → Physical s k 5 L → L.getLast?=some d →
  Hits s (d%5) L → ∃code,(pack L,code)∈rows s k (d%5)

/-- Chart completeness and physical replay give six rotations before extension
under a coordinate-invariant condition on the matching-colour multiplicities. -/
theorem adverse_exposes_of_coverage (cover : DenseCoverage) (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → Dense P →
    ∃m≤6,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true := by
  intro P nd law span dense
  obtain ⟨v,so,row,k,hk,atHole⟩ := adverse_local_coordinates r ord H D center far outer
  let E := localVertex r ord (D.f 0) v
  let s := localParameter r v
  let W := P.map E
  let L := W.map lab
  have ah : E h=atlasHole s k.val := by simpa [ElevenAtlas.atlasHole] using atHole
  obtain ⟨hd,A,y,T,shape⟩ := local_label_strip r ord (D.f 0) v D K R row head last nz
  have ph : Physical s.val k.val 5 L := uncoloured_physical r ord (D.f 0) v P h k nd law span ah hd ⟨A,y,T,shape⟩
  have rr : s.val∈[3,4,5,9] := by simpa using CubicTrap.HaarPentagon.natural_parameter s so
  have hh : k.val=0 ∨ k.val=4 := hk.elim (fun h=>.inl (h ▸ rfl)) (fun h=>.inr (h ▸ rfl))
  obtain ⟨d,hl⟩ : ∃d,L.getLast?=some d := by
    cases l : L.getLast? with
    | some z => exact ⟨z,rfl⟩
    | none =>
      have empty : L=[] := List.getLast?_eq_none_iff.mp l
      have size := ph.size
      simp [empty] at size
  have cut : Hits s.val (d%5) L :=
    hits_of_floor rr ph hl (local_floor r ord (D.f 0) v P dense)
  have mem := cover s.val k.val L d rr hh ph hl cut
  have len : W.length≤109 := by simpa only [L,List.length_map] using (le_of_eq ph.size)
  obtain ⟨m,mb,Q,z,trace,tip,contact⟩ := listed_exposes (P:=W) len mem
  have trace' : Rotations (adj s) m W Q := by simpa only [ZMod.natCast_zmod_val] using trace
  have sees : adj s z (E h)=true := by simpa only [←ah,ZMod.natCast_zmod_val] using contact
  obtain ⟨U,w,back⟩ := local_rotate_back r ord (D.f 0) v P h trace' tip sees
  exact ⟨m,mb,U,w,back⟩

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.adverse_exposes_of_coverage
