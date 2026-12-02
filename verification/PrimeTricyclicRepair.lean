import FiveUnitPacking
import FourBlockRepair
import TricyclicWeight

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
variable {p : ℕ} [Fact p.Prime]

/-- For every prime Haar parameter, three independent cycles in the occupied
strict tail still suffice for repair with one exchange of at most two edges. -/
theorem prime_tricyclic_adverse_repairs (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy (frame r) R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    Nat.card ((frame r).quotientGraph.induce O).edgeSet+1-Nat.card O≤3 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro P O nd law span safe rank
  by_contra bad
  let g := frame r
  let T := D.f 4::R
  let f := H.f i
  let S := shieldBlocks g f T
  have girth : 4≤g.quotientGraph.girth := by
    have floor := contact_quotient_girth_floor r ord
    split at floor <;> exact le_trans (by decide) floor
  have cap : Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+2 := by
    change Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤3 at rank
    omega
  obtain ⟨_,W,budget,degrees,unit,heavy⟩ := adverse_weight_budget (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad cap
  obtain ⟨stuck,_,⟨v,w,cycle⟩,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  have big : 4≤S.ncard := by
    let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) S
    have lo := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk (w.map emb.toHom) (cycle.map emb.injective)
    rw [SimpleGraph.Walk.length_map] at lo
    have hi := cycle.support_nodup.length_le_card
    simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at hi
    change w.length≤Fintype.card S at hi
    rw [←Nat.card_eq_fintype_card] at hi
    exact girth.trans (lo.trans hi)
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have tn := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : mate r f∉T := by
    rw [show mate r f=D.f 2 from outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have pack := sparse_pair_packing r ord tn tl long absent stuck (show T.head?=some (D.f 4) from rfl)
  obtain ⟨size,hit,zero⟩ := five_unit_packing S (SparseTerminal g f T (D.f 4))
    (g.block f) W big budget unit heavy pack
  apply bad
  apply adverse_four_blocks_repair (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz girth nd law span safe size hit
  intro v loc
  have eqv := degrees v
  rw [loc,zero] at eqv
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_tricyclic_adverse_repairs
