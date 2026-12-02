import AdverseCoordinates11
import ElevenAtlasCoverage
import ElevenAtlasChecks
import ChartCertificates.ElevenChartUnsat
namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
open ElevenAtlas ElevenAtlasCoverage

private theorem natural_parameter (s : ZMod 11) (order : orderOf s=5) :
    s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=9 := by
  have pow5 : s^5=1 := order ▸ pow_orderOf_eq_one s
  have ne : s≠1 := by rintro rfl; norm_num at order
  exact (show ∀t : Fin 11,(t : ZMod 11)^5=1 → (t : ZMod 11)≠1 →
    t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=9 from by decide +kernel)
    (⟨s.val,ZMod.val_lt s⟩ : Fin 11) pow5 ne

/-- A chart covering all its labelled paths and replaying their certificates
gives the same exact rotation bound on every original adverse ordering. -/
private theorem eleven_adverse_rotations_of_chart
    (traces : ∀s : ZMod 11, s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=9 →
      ∀k c : Fin 5,k=0 ∨ k=4 → ∀W : List (Vertex 11),
      Physical s.val k.val c.val (W.map OriginalContact110.lab) →
      ∃m≤8,∃Q z,Rotations (adj s) m W Q ∧ IsEnd Q z ∧ adj s z (atlasHole s k.val)=true)
    (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    (∀x : Vertex 11,x.2=c → ¬Uses P x (mate r x)) →
    ∃m≤8,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true := by
  intro P nd legal span clean
  obtain ⟨v,so,row,k,hk,atHole⟩ := adverse_local_coordinates r ord H D center far outer
  let E := localVertex r ord (D.f 0) v
  let s := localParameter r v
  let miss := localColour (D.f 0).2 v c
  let W := P.map E
  let L := W.map OriginalContact110.lab
  obtain ⟨ns,len,supp,edges,omission⟩ := local_label_conditions r ord (D.f 0) v P h c nd legal span clean
  obtain ⟨hd,A,y,T,shape⟩ := local_label_strip r ord (D.f 0) v D K R row head last nz
  have ah : E h=atlasHole s k.val := by simpa [ElevenAtlas.atlasHole] using atHole
  have sp (x : Nat) : x∈L ↔ x<110 ∧ x≠hole s.val k.val := by
    change x∈L ↔ x<110 ∧ x≠hole s.val k.val
    rw [←chart_hole_code,←ah]
    exact supp x
  have ph : Physical s.val k.val miss.val L := Physical.of_strip ns hd len sp edges omission shape
  obtain ⟨m,bound,Q,z,trace,tip,contact⟩ := traces s (natural_parameter s so) k miss hk W ph
  rw [←ah] at contact
  obtain ⟨U,w,rest⟩ := local_rotate_back r ord (D.f 0) v P h trace tip contact
  exact ⟨m,bound,U,w,rest⟩

/-- Every adverse four-colour order in the 110-vertex prime dihedrants can
bring one endpoint next to the omitted vertex in at most eight rotations. -/
theorem eleven_four_colour_adverse_exposes (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    (∀x : Vertex 11,x.2=c → ¬Uses P x (mate r x)) →
    ∃m≤8,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true := by
  apply eleven_adverse_rotations_of_chart _ r ord H D center far outer K R head last nz c
  intro s good k miss kh W ph
  have rr : s.val∈[3,4,5,9] := by simpa using good
  have hh : k.val=0 ∨ k.val=4 := kh.elim (fun h=>.inl (h ▸ rfl)) (fun h=>.inr (h ▸ rfl))
  have cert := all_charts_unsat s.val k.val miss.val good hh miss.isLt
  have mem := coverage_of_unsat rr ph _ _ cert
  have len : W.length≤109 := by simpa using (le_of_eq ph.size)
  have trace := listed_path_exposes len mem
  simpa only [ZMod.natCast_zmod_val] using trace

/-- In the same four-colour case the original deficient-one path satisfies
the one-exchange protocol, with no exchange required for these repairs. -/
theorem eleven_four_colour_adverse_repairs (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    (∀x : Vertex 11,x.2=c → ¬Uses P x (mate r x)) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd legal span clean
  obtain ⟨_,_,_,_,trace,tip,contact⟩ := eleven_four_colour_adverse_exposes r ord H D
    center far outer K R head last nz c nd legal span clean
  exact eleven_endpoint_repair r h nd legal span trace tip contact

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.eleven_four_colour_adverse_exposes
#print axioms CubicTrap.HaarPentagon.eleven_four_colour_adverse_repairs
