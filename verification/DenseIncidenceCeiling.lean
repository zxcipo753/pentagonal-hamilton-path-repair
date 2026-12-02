import DenseBlockSaturation
import DenseChartCounts
import DenseChartGeometry
import DenseAdverseTransport
namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage ElevenAtlas OriginalContact110 Posa PosaExchange Alternating SharpRepair PentagonFactor PentEscape
open private CubicTrap.PaletteDistance.internal from PaletteDistance
open private CubicTrap.HaarPentagon.DenseEleven.orientations CubicTrap.HaarPentagon.DenseEleven.matching_pairs
  CubicTrap.HaarPentagon.DenseEleven.leftEdge from DenseChartCounts
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem from ElevenAtlasCoverage
open private CubicTrap.HaarPentagon.DenseEleven.marks_map CubicTrap.HaarPentagon.DenseEleven.tips_map from DenseChartGeometry
open private CubicTrap.HaarPentagon.natural_parameter from ElevenAdverseRepair
open private CubicTrap.HaarPentagon.label_properties from AdverseCoordinates11
open scoped Classical

private theorem colour_cap {r k m : Nat} {P : List Nat} (hr : r∈[3,4,5,9]) (p : Physical r k m P)
    (c : Fin 5) :
    PaletteDistance.internalCount (fun n : Nat=>decide (n%5=c.val)) P ≤
      ∑b : Fin 11,if Used r P (5*b.val+c.val) then 1 else 0 := by
  classical
  let C := fun n : Nat=>decide (n%5=c.val)
  let E := (edges P).filter (fun t=>CubicTrap.PaletteDistance.internal C t=true)
  let A : Finset (Sym2 Nat) := ⟨E,(CubicTrap.PentagonFactor.edges_nodup p.nodup).filter _⟩
  let B : Finset (Fin 11) := Finset.univ.filter (fun b=>Used r P (5*b.val+c.val))
  let edge := fun i : Fin 11=>CubicTrap.HaarPentagon.DenseEleven.leftEdge r c.val i.val
  have locate {u v : Nat} (f : Follows P u v) (cu : u%5=c.val) (cv : v%5=c.val)
      (used : Uses P u v) : s(u,v)∈B.image edge := by
    obtain ⟨i,id⟩ := CubicTrap.HaarPentagon.DenseEleven.matching_pairs r u v hr
      ((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem f).1).1 c cu cv (p.legal _ _ f)
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,id.symm⟩
    have hit : Uses P (5*i.val+c.val) (step r (5*i.val+c.val) 2) := by
      change CubicTrap.HaarPentagon.DenseEleven.leftEdge r c.val i.val ∈ edges P
      rw [←id]
      exact used
    exact CubicTrap.HaarPentagon.DenseEleven.orientations P hit
  have sub : A⊆B.image edge := by
    intro t ht
    change t∈E at ht
    obtain ⟨hit,col⟩ := Multiset.mem_filter.mp ht
    induction t using Sym2.inductionOn with
    | _ u v =>
      change (decide (u%5=c.val) && decide (v%5=c.val))=true at col
      obtain ⟨cu,cv⟩ := Bool.and_eq_true_iff.mp col
      rcases CubicTrap.HaarPentagon.DenseEleven.orientations P (show Uses P u v from hit) with f|f
      · exact locate f (of_decide_eq_true cu) (of_decide_eq_true cv) hit
      · rw [Sym2.eq_swap]
        exact locate f (of_decide_eq_true cv) (of_decide_eq_true cu) (show Uses P v u by change s(v,u)∈edges P; rw [Sym2.eq_swap]; exact hit)
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.sum_boole]
  change (edges P).countP (fun t=>CubicTrap.PaletteDistance.internal C t=true)≤B.card
  simpa [A,E,Multiset.countP_eq_card_filter] using le

theorem normalized_ceiling {r hh : Nat} {P : List Nat} (hr : r∈[3,4,5,9]) (hk : hh=0 ∨ hh=4)
    (p : Physical r hh 5 P) :
    ∃c : Fin 5,let C:=fun n : Nat=>decide (n%5=c.val)
      2*PaletteDistance.internalCount C P+PaletteDistance.tips C P≤17 := by
  classical
  by_contra! no
  have all18 (c : Fin 5) : let C:=fun n : Nat=>decide (n%5=c.val)
      18≤2*PaletteDistance.internalCount C P+PaletteDistance.tips C P := by
    have n := no c
    dsimp only at n ⊢
    omega
  obtain ⟨d,last⟩ : ∃d,P.getLast?=some d := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr
    (by intro hz; simpa [hz] using p.size))
  have hits : Hits r (d%5) P := hits_of_floor hr p last (fun c=>(Nat.le_trans (by decide : 17≤18) (all18 c)))
  obtain ⟨_,ne,tot,_,_,_⟩ := exact_side_degrees hr hk p last hits
  have nine (c : Fin 5) : 9≤∑b : Fin 11,if Used r P (5*b.val+c.val) then 1 else 0 := by
    let C := fun n : Nat=>decide (n%5=c.val)
    have small : PaletteDistance.tips C P≤1 := by
      change ((P.head?.map (fun x=>(C x).toNat)).getD 0)+((P.getLast?.map (fun x=>(C x).toNat)).getD 0)≤1
      simp only [p.head,last,Option.map_some,Option.getD_some,C,Nat.zero_mod]
      by_cases h0 : 0=c.val <;> by_cases hd : d%5=c.val <;> simp_all
    have hc := all18 c
    have ub := colour_cap hr p c
    change 18≤2*PaletteDistance.internalCount C P+PaletteDistance.tips C P at hc
    change PaletteDistance.internalCount C P≤_ at ub
    omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>nine c)
  have wrong : 45≤sideTotal r P 0 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sideTotal,Nat.add_zero,
      Finset.sum_comm (s:=@Finset.univ (Fin 11) _) (t:=@Finset.univ (Fin 5) _)] using all
  omega

private theorem local_floor_at (bound : Nat) (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (den : ∀c : Fin 5,bound ≤ 2*PaletteDistance.internalCount (fun x : Vertex 11=>decide (x.2=c)) P + PaletteDistance.tips (fun x : Vertex 11=>decide (x.2=c)) P) (c : Fin 5) :
    let L := (P.map (localVertex r ord a v)).map lab
    let C := fun n : Nat => decide (n%5=c.val)
    bound ≤ 2*PaletteDistance.internalCount C L + PaletteDistance.tips C L := by
  intro L C
  obtain ⟨k,hk⟩ := (show ∀(i : Fin 5) (v : Bool) (c : Fin 5),∃k : Fin 5,∀b : Fin 5,
    (localColour i v b).val=c.val ↔ b=k from by decide +kernel) a.2 v c
  let F := lab ∘ localVertex r ord a v
  let S := fun x : Vertex 11=>decide (x.2=k)
  have ok (x : Vertex 11) : C (F x)=S x := by
    change decide (lab (localVertex r ord a v x)%5=c.val)=decide (x.2=k)
    rw [(CubicTrap.HaarPentagon.label_properties _).2]
    change decide ((localColour a.2 v x.2).val=c.val)=decide (x.2=k)
    simp only [hk x.2]
  have eqL : L=P.map F := by simp [L,F]
  rw [eqL]
  rw [CubicTrap.HaarPentagon.DenseEleven.marks_map F S C ok P,CubicTrap.HaarPentagon.DenseEleven.tips_map F S C ok P]
  exact den k

/-- Seventeen is the largest possible value of the least colour incidence on an adverse path. -/
theorem adverse_incidence_ceiling (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃ c : Fin 5,let C:=fun v : Vertex 11=>decide (v.2=c)
      2*PaletteDistance.internalCount C P+PaletteDistance.tips C P≤17 := by
  intro P nd law span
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
  obtain ⟨c,cap⟩ := normalized_ceiling rr hh ph
  by_contra! bad
  have den (c : Fin 5) : 18≤2*PaletteDistance.internalCount (fun x : Vertex 11=>decide (x.2=c)) P +
      PaletteDistance.tips (fun x : Vertex 11=>decide (x.2=c)) P := by
    have contra := bad c
    dsimp only at contra
    omega
  have over := local_floor_at 18 r ord (D.f 0) v P den c
  change 18 ≤ 2*PaletteDistance.internalCount (fun n : Nat=>decide (n%5=c.val)) L+
    PaletteDistance.tips (fun n : Nat=>decide (n%5=c.val)) L at over
  dsimp only at cap
  omega

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.normalized_ceiling
#print axioms CubicTrap.HaarPentagon.DenseEleven.adverse_incidence_ceiling
