import ElevenAdverseRepair
import PaletteWitness110
import PaletteOverlapRows
import PaletteNearest110
namespace CubicTrap.HaarPentagon.PaletteChartOverlap
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape OriginalContact110
open ElevenAtlas ElevenAtlasCoverage PaletteWitness110

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
private abbrev s0 : ZMod 11 := 3
private abbrev E (a : Vertex 11) (v : Bool) := localVertex s0 multiplier_order a v
private def coordinateLabel (a : Vertex 11) (v : Bool) (P : List (Vertex 11)) :=
  (P.map (E a v)).map lab

private def ef (a : Vertex 11) (v : Bool) (x : Vertex 11) : Vertex 11 :=
  ((xor x.1.1 a.1.1,(if a.1.1 then -(x.1.2-a.1.2) else x.1.2-a.1.2)*(port s0 a.2)^4),
    localColour a.2 v x.2)

private theorem ef_eq (a : Vertex 11) (v : Bool) : (E a v : Vertex 11 → Vertex 11)=ef a v := by
  funext x
  have unit : ∀ c : Fin 5,(port s0 c)^4 * port s0 c=1 := by decide +kernel
  have inv : (port s0 a.2)⁻¹=(port s0 a.2)^4 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [mul_comm]; exact unit _)
  change ((_, _*(port s0 a.2)⁻¹),_) = _
  rw [inv]
  rfl

private theorem par (v : Bool) : localParameter s0 v=(if v then 4 else 3 : ZMod 11) := by
  cases v
  · rfl
  · exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

/-- The four possible choices of outer frame when the physical hole is fixed. -/
private theorem frames : ∀(a : Vertex 11) (v : Bool) (k : Fin 5),
    (k=0 ∨ k=4) → E a v (atlasHole s0 4)=atlasHole (localParameter s0 v) k.val →
    (a=vtx 0 ∧ v=false ∧ k=4) ∨ (a=vtx 4 ∧ v=true ∧ k=0) ∨
    (a=vtx 33 ∧ v=true ∧ k=4) ∨ (a=vtx 34 ∧ v=false ∧ k=0) := by
  simp_rw [ef_eq,par]
  decide +kernel

private def Bound (mask : Nat) (entry : Nat × Nat) : Bool :=
  decide (26 ≤ missingCount mask (unpack 109 entry.1))

private def Tables : Prop :=
  (∀c : Fin 5,(atlas 3 4 c.val).all (Bound mask0)=true) ∧
  (∀c : Fin 5,(atlas 4 0 c.val).all (Bound mask4)=true) ∧
  (∀c : Fin 5,(atlas 4 4 c.val).all (Bound mask33)=true) ∧
  (∀c : Fin 5,(atlas 3 0 c.val).all (Bound mask34)=true)

private theorem source_table (tab : Tables) (a : Vertex 11) (v : Bool) (k c : Fin 5)
    (hk : k=0 ∨ k=4) (atHole : E a v (atlasHole s0 4)=atlasHole (localParameter s0 v) k.val) :
    ∃mask : Nat,missingCount mask (coordinateLabel a v path)=0 ∧
      (atlas (localParameter s0 v).val k.val c.val).all (Bound mask)=true := by
  rcases frames a v k hk atHole with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨mask0,by rw [coordinateLabel,ef_eq]; decide +kernel,by simpa only [par] using tab.1 c⟩
  · exact ⟨mask4,by rw [coordinateLabel,ef_eq]; decide +kernel,by simpa only [par] using tab.2.1 c⟩
  · exact ⟨mask33,by rw [coordinateLabel,ef_eq]; decide +kernel,by simpa only [par] using tab.2.2.1 c⟩
  · exact ⟨mask34,by rw [coordinateLabel,ef_eq]; decide +kernel,by simpa only [par] using tab.2.2.2 c⟩

open private CubicTrap.HoleSubdivision.map_budget from HoleFullProtocol
private theorem via_table (tab : Tables)
    (H D : Rim (adj s0) (mate s0)) {i : Fin 5} (center : mate s0 (H.f 0)=atlasHole s0 4)
    (far : i=2 ∨ i=3) (outer : mate s0 (H.f i)=D.f 2) (K R : List (Vertex 11))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (c : Fin 5) {d : Nat} :
    let Q := K++D.f 2::D.f 3::D.f 4::R
    Q.Nodup → EdgeChain (adj s0) Q → (∀x,x∈Q ↔ x≠atlasHole s0 4) →
    (∀x : Vertex 11,x.2=c → ¬Uses Q x (mate s0 x)) → AtMost d path Q → 26≤d := by
  intro Q nd legal span clean cost
  obtain ⟨v,so,row,k,hk,atHole⟩ := adverse_local_coordinates s0 multiplier_order H D center far outer
  let a := D.f 0
  let s := localParameter s0 v
  let miss := localColour a.2 v c
  let L := coordinateLabel a v Q
  obtain ⟨ns,len,supp,edges,omission⟩ := local_label_conditions s0 multiplier_order a v Q _ c nd legal span clean
  obtain ⟨hd,A,y,T,shape⟩ := local_label_strip s0 multiplier_order a v D K R row head last nz
  have ah : E a v (atlasHole s0 4)=atlasHole s k.val := by simpa [ElevenAtlas.atlasHole] using atHole
  have sp (x : Nat) : x∈L ↔ x<110 ∧ x≠hole s.val k.val := by
    change x∈L ↔ x<110 ∧ x≠hole s.val k.val
    rw [←chart_hole_code,←ah]
    exact supp x
  have ph : Physical s.val k.val miss.val L := Physical.of_strip ns hd len sp edges omission shape
  have rr : s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=9 := by dsimp only [s]; rw [par]; cases v <;> decide
  have hh : k.val=0 ∨ k.val=4 := hk.elim (fun i=>.inl (i ▸ rfl)) (fun i=>.inr (i ▸ rfl))
  have uns := all_charts_unsat s.val k.val miss.val rr hh miss.isLt
  obtain ⟨entry,mem,keyeq⟩ := coverage_of_unsat (by simpa using rr) ph _ _ uns
  obtain ⟨mask,empty,gap⟩ := source_table tab a v k miss hk ah
  have bound := List.all_eq_true.mp gap entry mem
  change decide (26≤missingCount mask (unpack 109 entry.1))=true at bound
  have dig (x) (mem : x∈L) : x<110 := ((sp x).mp mem).1
  rw [keyeq,unpack_pack dig (le_of_eq len)] at bound
  have cb := CubicTrap.HoleSubdivision.map_budget lab (CubicTrap.HoleSubdivision.map_budget (E a v) cost)
  have lower := count_le_add_budget mask cb
  change missingCount mask L ≤ missingCount mask (coordinateLabel a v path)+d at lower
  rw [empty] at lower
  exact (of_decide_eq_true bound).trans (by simpa using lower)

/-- The previously solved four-colour adverse orders, allowing either far port
and every coordinatization at the actual fixed hole. -/
def FourColourStrip (Q : List (Vertex 11)) : Prop :=
  Q.Nodup ∧ EdgeChain (adj s0) Q ∧ (∀x,x∈Q ↔ x≠atlasHole s0 4) ∧
  ∃ (H D : Rim (adj s0) (mate s0)) (i c : Fin 5) (K R : List (Vertex 11)),
    mate s0 (H.f 0)=atlasHole s0 4 ∧ (i=2 ∨ i=3) ∧ mate s0 (H.f i)=D.f 2 ∧
    K.head?=some (D.f 0) ∧ K.getLast?=some (D.f 1) ∧ R≠[] ∧
    Q=K++D.f 2::D.f 3::D.f 4::R ∧ ¬Uses Q (H.f i) (D.f 2) ∧
    (∀x : Vertex 11,x.2=c → ¬Uses Q x (mate s0 x))

private theorem sharp_lower (tab : Tables) {Q : List (Vertex 11)} {d : Nat}
    (four : FourColourStrip Q) (cost : AtMost d path Q) : 26≤d := by
  rcases four with ⟨nd,legal,span,H,D,i,c,K,R,center,far,outer,hd,tl,nz,rfl,_,miss⟩
  exact via_table tab H D center far outer K R hd tl nz c nd legal span miss cost

private theorem witness_table : Tables :=
  ⟨checked0,checked4,checked33,checked34⟩

/-- At least 26 edge replacements are required to reach any previously solved
four-colour adverse strip, even in reverse order or in a different outer pentagon. -/
theorem adverse_target_distance {Q : List (Vertex 11)} {d : Nat}
    (four : FourColourStrip Q ∨ FourColourStrip Q.reverse) (cost : AtMost d path Q) : 26≤d := by
  rcases four with hf|hb
  · exact sharp_lower witness_table hf cost
  · apply sharp_lower witness_table hb
    simpa only [AtMost,reverse_edges] using cost

/-- The same bound applies across alternating end choices before and after one
exchange. An exchange replacing two edges pays at most two units. -/
theorem protocol_to_adverse {a k b : Nat} {u v Q : List (Vertex 11)}
    (pre : Rotations (adj s0) a path u) (swap : AtMost k u v)
    (post : Rotations (adj s0) b v Q) (four : FourColourStrip Q ∨ FourColourStrip Q.reverse) :
    26≤a+k+b :=
  adverse_target_distance four (budget_trans (budget_trans pre.budget swap) post.budget)

/-- The lower bound is sharp when measuring just the number of replaced
undirected edges, without imposing intermediate path moves. -/
theorem attained_distance : FourColourStrip nearPath ∧ AtMost 26 path nearPath := by
  have ⟨nd,legal,span,hd,tl,nz,form,miss,safe⟩ := nearest_properties
  have ⟨_,_,_,_,_,_,_,center,outer,_⟩ := adverse_path
  exact ⟨⟨nd,legal,span,innerRim,outerRim,3,3,nearPath.take 35,nearPath.drop 38,
    center,.inr rfl,outer,hd,tl,nz,form,safe,miss⟩,nearest_cost⟩

end CubicTrap.HaarPentagon.PaletteChartOverlap
#print axioms CubicTrap.HaarPentagon.PaletteChartOverlap.protocol_to_adverse
#print axioms CubicTrap.HaarPentagon.PaletteChartOverlap.attained_distance
