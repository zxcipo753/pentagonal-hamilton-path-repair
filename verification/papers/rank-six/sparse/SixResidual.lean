import SevenExcluded
import SparseShieldCycle

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk
  CubicTrap.PentagonFactor.CrossedContacts.shortest_edges from LongTailEquality
open private CubicTrap.PentagonFactor.chosen_hop CubicTrap.PentagonFactor.shield_lift_missing from SquareRouteDisagreement
open private segment_edge_absent from UnattainedShield
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Every remaining rank-six obstruction has a chordless hexagon of attained blocks,
including the protected block. At most two of its six sites can be sparse. -/
theorem rank_six_failure_residual_hexagon (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∃b : Fin 6 → Block p,Function.Injective b ∧ b 0=g.block (H.f i) ∧ (∀j,b j∈S) ∧
      (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
      (∀j x,x∈S → g.quotientGraph.Adj (b j) x → x=b (j-1) ∨ x=b (j+1)) ∧
      (∀x∈S,∃j,b j=x) ∧
      (Finset.univ.filter (fun j=>SparseTerminal g (H.f i) T (D.f 4) (b j))).card≤2 := by
  classical
  intro g P O T S nd law span rank bad
  obtain ⟨small,atF⟩ := rank_six_failure_six_attained r ord away H D center far outer K R head last nz nd law span rank bad
  change S.ncard=6 at small
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  have lower : 6≤g.quotientGraph.girth := by simpa [g,away] using contact_quotient_girth_floor r ord
  obtain ⟨stuck,_,⟨a,w,c⟩,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad
  obtain ⟨b,inj,b0,inc,ring,pair,cover⟩ : ∃ b : Fin 6 → Block p, Function.Injective b ∧ b 0=g.block (H.f i) ∧
      (∀j,b j∈S) ∧ (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
      (∀j x,x∈S → g.quotientGraph.Adj (b j) x → x=b (j-1) ∨ x=b (j+1)) ∧
      (∀x∈S,∃j,b j=x) := by
    letI := Fintype.ofFinite S
    let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) S
    let walk :=  w.map emb.toHom
    have cv : walk.IsCycle := c.map emb.injective
    have wl : walk.length=w.length := SimpleGraph.Walk.length_map _ _
    have wt : w.support.tail.toFinset.card=w.length := by
      rw [List.toFinset_card_of_nodup c.support_nodup,List.length_tail,SimpleGraph.Walk.length_support]
      omega
    have size : Fintype.card S=6 := by simpa only [←Nat.card_eq_fintype_card] using small
    have ub := Finset.card_le_univ w.support.tail.toFinset
    change w.support.tail.toFinset.card ≤ Fintype.card S at ub
    have lb := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk walk cv
    have len : walk.length=6 := by omega
    have every : w.support.tail.toFinset=Finset.univ := Finset.eq_univ_of_card _ (by
      change w.support.tail.toFinset.card=Fintype.card S
      omega)
    have verts (x : Block p) : x∈S ↔ x∈walk.support.tail := by
      constructor
      · intro mem
        have ws : (⟨x,mem⟩ : S) ∈ w.support.tail := by
          apply List.mem_toFinset.mp
          rw [every]
          exact Finset.mem_univ _
        have mapped := List.mem_map_of_mem (f:=emb.toHom) ws
        simpa only [walk,SimpleGraph.Walk.support_map,List.map_tail] using mapped
      · intro mem
        have mapped : x∈w.support.tail.map emb.toHom := by
          simpa only [walk,SimpleGraph.Walk.support_map,List.map_tail] using mem
        obtain ⟨x',_,rfl⟩ := List.mem_map.mp mapped
        exact x'.property
    apply induced_hexagon_coordinates g.quotientGraph S atF walk cv len verts
    intro x hx y hy edge
    exact CubicTrap.PentagonFactor.CrossedContacts.shortest_edges g.quotientGraph walk cv (by omega)
      (List.mem_of_mem_tail ((verts x).mp hx)) ((verts y).mp hy) edge

  refine ⟨b,inj,b0,inc,ring,pair,cover,?_⟩
  let sp (j : Fin 6) := SparseTerminal g (H.f i) T (D.f 4) (b j)
  let Z := Finset.univ.filter sp
  have hZ (j) : j∈Z ↔ sp j := by simp [Z]
  have zero : 0∉ Z := by rintro m; obtain ⟨_,_,_,off,_⟩ := (hZ 0).mp m; exact off b0
  have fives : ¬(1∈Z ∧ 5∈Z) := by
    rintro ⟨one,five⟩
    exact bad (sparse_shield_cycle_repairs (n:=3) (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
      H D center far outer K R head last nz nd law span safe b inj b0 ring (fun j _=>pair j)
      (inc 0) (inc 1) ((hZ 1).mp one) ((hZ 5).mp five))
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : g.mate (H.f i)∉T := by
    change mate r (H.f i)∉T
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have safeT : ¬Uses T (H.f i) (g.mate (H.f i)) := fun use=>absent (uses_mem_right use)
  have noAdj (j : Fin 6) (m : j∈Z) : j+1∉Z := by
    intro n
    obtain ⟨Q,z,run,tip,loc⟩ := inc j
    have off : g.block z≠g.block (H.f i) := fun eqv=>((hZ j).mp m).choose_spec.2.2.1 (loc.symm.trans eqv)
    obtain ⟨u,U,_,hop,su,du,ru,_,_⟩ := CubicTrap.PentagonFactor.chosen_hop (simple_ports r ord) nt tl long absent stuck run tip off
      (fun v mem ed=>(pair j v mem (loc ▸ ed)).symm)
    obtain ⟨V,quiet,cr⟩ := hop
    have rv := CubicTrap.PentagonFactor.shield_lift_missing (g:=g) (f:=H.f i) absent (run.ordinary.trans quiet.root)
    exact sparse_cross_separated g nt tl safeT stuck (show T.head?=some (D.f 4) from rfl) rv ru cr
      ⟨(su.trans loc) ▸ (hZ j).mp m,du ▸ (hZ (j+1)).mp n⟩
  have bound : ∀Z : Finset (Fin 6), 0∉Z → ¬(1∈Z ∧ 5∈Z) →
      (∀j∈Z,j+1∉Z) → Z.card≤2 := by decide +kernel
  exact bound Z zero fives noAdj

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_failure_residual_hexagon
