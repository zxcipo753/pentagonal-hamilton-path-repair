import AdverseWeightGeneral
import AdverseMaximumWeight
import MaximumPortPacking
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
variable {p : ℕ} [Fact p.Prime]

/-- At every cycle rank, a failed adverse path forces the combined number of
attained blocks and nonsparse attained blocks to be at most twice the cycle
rank of the occupied strict tail. The attained set contains a quotient cycle,
and at least three of its blocks are nonsparse. -/
theorem prime_adverse_rank_obstruction (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let B := S \ {v | SparseTerminal g (H.f i) T (D.f 4) v}
    let β := Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    g.quotientGraph.girth ≤ S.ncard ∧ 3 ≤ B.ncard ∧ S.ncard+B.ncard ≤ 2*β ∧
      S.ncard ≤ B.ncard + B.ncard.choose 2 ∧
      (g.block (H.f i) ∉ S → S.ncard+B.ncard+2 ≤ 2*β) := by
  classical
  intro g P O T S B β nd law span safe bad
  let k := Nat.card (g.quotientGraph.induce O).edgeSet - Nat.card O
  have base : Nat.card O ≤ Nat.card (g.quotientGraph.induce O).edgeSet := by
    by_contra! low
    apply bad
    apply prime_tricyclic_adverse_repairs r ord H D center far outer K R head last nz nd law span safe
    change Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O ≤ 3
    omega
  have cap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O + k := by dsimp [k]; omega
  have bk : β = k+1 := by dsimp [β,k]; omega
  obtain ⟨inc,W,budget,deg,unit,dense⟩ := adverse_weight_budget_general k (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad cap
  obtain ⟨stuck,_,⟨v,w,cycle⟩,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  have size : g.quotientGraph.girth ≤ S.ncard := by
    let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) S
    have lo := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk (w.map emb.toHom) (cycle.map emb.injective)
    rw [SimpleGraph.Walk.length_map] at lo
    have hi := cycle.support_nodup.length_le_card
    simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at hi
    change w.length≤Fintype.card S at hi
    rw [←Nat.card_eq_fintype_card] at hi
    exact lo.trans hi
  have floor := contact_quotient_girth_floor r ord
  have big : 4≤S.ncard := by
    apply le_trans _ size
    split at floor <;> exact le_trans (by decide) floor
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have tn := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2 ≤ T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : mate r (H.f i) ∉ T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have packing := sparse_pair_packing r ord tn tl long absent stuck (show T.head?=some (D.f 4) from rfl)
  let thin := SparseTerminal g (H.f i) T (D.f 4)
  have maxWeight := adverse_maximum_weight (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad inc W deg
  obtain ⟨total,without⟩ := attained_weight_packing S thin _ W _ budget unit dense maxWeight
  have third := nonsparse_card_lower S thin big packing
  refine ⟨size,third,?_,?_,?_⟩
  · change S.ncard + (S \ {v | thin v}).ncard ≤ 2*β
    omega
  · have partition := Set.ncard_union_eq (s:=S ∩ {v | thin v}) (t:=B) (by
      apply Set.disjoint_left.mpr
      intro x hx xb; exact xb.2 hx.2)
    have join : (S ∩ {v | thin v}) ∪ B = S := by ext v; simp [B,thin]
    change (S ∩ {v | thin v}).ncard ≤ B.ncard.choose 2 at packing
    rw [join] at partition
    omega
  · intro absentF
    have bound := without absentF
    change S.ncard+(S \ {v | thin v}).ncard+2 ≤ 2*β
    omega

/-- Away from eleven, every adverse strict tail of cycle rank at most four
repairs under the full one-exchange protocol, independently of its palette. -/
theorem prime_rank_four_away (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 4 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro g P O nd law span safe rank
  by_contra failure
  obtain ⟨width,three,capacity,_⟩ := prime_adverse_rank_obstruction r ord H D center far outer K R head last nz
    nd law span safe failure
  have girth := contact_quotient_girth_floor r ord
  rw [if_neg away] at girth
  change Nat.card ((frame r).quotientGraph.induce (tailOccupancy (frame r) R)).edgeSet+1-
    Nat.card (tailOccupancy (frame r) R) ≤ 4 at rank
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_adverse_rank_obstruction
#print axioms CubicTrap.HaarPentagon.prime_rank_four_away
