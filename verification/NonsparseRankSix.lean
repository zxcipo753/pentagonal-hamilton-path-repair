import RankSixSpine
import InducedHexagon
import PrimeRankFour

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk
  CubicTrap.PentagonFactor.CrossedContacts.shortest_edges from LongTailEquality
variable {p : ℕ} [Fact p.Prime]

/-- At rank at most six, failure with no sparse attained block forces
exactly six attained blocks, inducing a hexagon through the shield. -/
theorem nonsparse_failure_hexagon (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O=6 ∧
      ∃ b : Fin 6 → Block p, Function.Injective b ∧ b 0=g.block (H.f i) ∧
        (∀j,b j∈S) ∧ (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
        (∀j x,x∈S → g.quotientGraph.Adj (b j) x → x=b (j-1) ∨ x=b (j+1)) ∧
        (∀x∈S,∃j,b j=x) := by
  classical
  intro g P O T S nd law span rank dense bad
  let B := S \ {v | SparseTerminal g (H.f i) T (D.f 4) v}
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  obtain ⟨girth,_,cap,_,outside⟩ := prime_adverse_rank_obstruction r ord H D center far outer K R head last nz
    nd law span safe bad
  have same : B=S := by
    ext x
    exact ⟨fun hx=>hx.1,fun hx=>⟨hx,dense x hx⟩⟩
  change g.quotientGraph.girth≤S.ncard at girth
  change S.ncard+B.ncard≤2*(Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O) at cap
  rw [same] at cap
  have lower : 6≤g.quotientGraph.girth := by simpa [away,g] using contact_quotient_girth_floor r ord
  have small : S.ncard=6 := by omega
  have hit : g.block (H.f i)∈S := by
    by_contra miss
    have h := outside miss
    change S.ncard+B.ncard+2≤2*(Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O) at h
    rw [same] at h
    omega
  refine ⟨by omega,?_⟩
  obtain ⟨_,_,⟨a,w,c⟩,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  letI := Fintype.ofFinite S
  let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) S
  let v := w.map emb.toHom
  have cv : v.IsCycle := c.map emb.injective
  have wl : v.length=w.length := SimpleGraph.Walk.length_map _ _
  have wt : w.support.tail.toFinset.card=w.length := by
    rw [List.toFinset_card_of_nodup c.support_nodup,List.length_tail,SimpleGraph.Walk.length_support]
    omega
  have size : Fintype.card S=6 := by simpa only [←Nat.card_eq_fintype_card] using small
  have ub := Finset.card_le_univ w.support.tail.toFinset
  change w.support.tail.toFinset.card ≤ Fintype.card S at ub
  have lb := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk v cv
  have len : v.length=6 := by omega
  have every : w.support.tail.toFinset=Finset.univ := Finset.eq_univ_of_card _ (by
    change w.support.tail.toFinset.card=Fintype.card S
    omega)
  have verts (x : Block p) : x∈S ↔ x∈v.support.tail := by
    constructor
    · intro mem
      have ws : (⟨x,mem⟩ : S) ∈ w.support.tail := by
        apply List.mem_toFinset.mp
        rw [every]
        exact Finset.mem_univ _
      have mapped := List.mem_map_of_mem (f:=emb.toHom) ws
      simpa only [v,SimpleGraph.Walk.support_map,List.map_tail] using mapped
    · intro mem
      have mapped : x∈w.support.tail.map emb.toHom := by
        simpa only [v,SimpleGraph.Walk.support_map,List.map_tail] using mem
      obtain ⟨x',_,rfl⟩ := List.mem_map.mp mapped
      exact x'.property
  apply induced_hexagon_coordinates g.quotientGraph S hit v cv len verts
  intro x hx y hy edge
  exact CubicTrap.PentagonFactor.CrossedContacts.shortest_edges g.quotientGraph v cv (by omega)
    (List.mem_of_mem_tail ((verts x).mp hx)) ((verts y).mp hy) edge

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_failure_hexagon
