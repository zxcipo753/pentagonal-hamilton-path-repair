import AdverseBranchCycle
import BranchCycleRank
import TailBlockDegree

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
variable {α ι : Type} {e : α → α → Bool}

/-- All quotient vertices represented strictly after the fourth port. -/
def tailOccupancy (g : Frame α ι e) (R : List α) : Set ι := {b | ∃x∈R,g.block x=b}

private theorem live_in_block (g : Frame α ι e) (b : ι) (h : α) :
    ∃x,g.block x=b ∧ x≠h := by
  let atPort (j : Fin 5) := g.coord.symm (b,j)
  have loc (j) : g.block (atPort j)=b := congrArg Prod.fst (g.coord.apply_symm_apply _)
  by_cases eqv : atPort 0=h
  · refine ⟨atPort 1,loc _,fun bad=>?_⟩
    have ij : (1:Fin 5)=0 := congrArg Prod.snd (g.coord.symm.injective (bad.trans eqv.symm))
    contradiction
  · exact ⟨atPort 0,loc _,eqv⟩

/-- The block immediately after the seam is the destination of its matching edge. -/
private theorem seam_neighbour (D : Rim e m) {K : List α} {a : α} {S : List α}
    (head : K.head?=some (D.f 0)) (nd : (K++D.f 2::D.f 3::D.f 4::a::S).Nodup)
    (law : EdgeChain e (K++D.f 2::D.f 3::D.f 4::a::S)) : a=m (D.f 4) := by
  have l := (List.chain'_append.mp law).2.1
  have adj := (List.chain'_cons.mp (List.chain'_cons.mp (List.chain'_cons.mp l).2).2).1
  have split : ((K++[D.f 2,D.f 3,D.f 4])++a::S).Nodup := by simpa using nd
  have dis := (List.nodup_append.mp split).2.2
  rcases (D.adj 4 a).mp adj with back|front|mate
  · exact (dis (show D.f 3∈K++[D.f 2,D.f 3,D.f 4] by simp)
      (show D.f 3∈a::S by rw [back]; exact .head _)).elim
  · exact (dis (List.mem_append_left _ (List.mem_of_mem_head? (Option.mem_def.mpr head)))
      (show D.f 0∈a::S by rw [front]; exact .head _)).elim
  · exact mate

/-- An adverse path that fails the full repair protocol forces enough
edges among the quotient blocks strictly after the fourth port. -/
theorem adverse_tail_cycle_rank [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      ∃j,∃w : (g.quotientGraph.induce O).Walk j j,w.IsCycle ∧
        2*Nat.card O+w.length≤2*Nat.card (g.quotientGraph.induce O).edgeSet+3 := by
  classical
  intro P O nd law span safe
  rcases adverse_branch_cycle G g simple rep H D center far outer K R head last nz nd law span safe
    with yes|⟨j,c,cy⟩
  · exact .inl yes
  right
  let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
  let A := g.quotientGraph.induce O
  have inclusion : E⊆O := by
    intro b eb
    obtain ⟨x,xb,live⟩ := live_in_block g b h
    exact ⟨x,eb.2.1 x xb live,xb⟩
  let emb := g.quotientGraph.induceHomOfLE inclusion
  let w : A.Walk (emb j) (emb j) := c.map emb.toHom
  have cycle : w.IsCycle := cy.map emb.injective
  let C := w.support.tail.toFinset
  have len : C.card=w.length := by
    rw [show C=w.support.tail.toFinset from rfl,List.toFinset_card_of_nodup cycle.support_nodup,
      List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel]
  have on {b : O} (mem : b∈C) : b.val∈E := by
    have hmem := List.mem_of_mem_tail (List.mem_toFinset.mp mem)
    change b∈(c.map emb.toHom).support at hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hmem
    exact u.property
  let y := R.head nz
  let d := R.getLast nz
  have first : R.head?=some y := List.head?_eq_head nz
  have final : R.getLast?=some d := List.getLast?_eq_getLast nz
  have seam : y=g.mate (D.f 4) := by
    obtain ⟨S,form⟩ := List.head?_eq_some_iff.mp first
    apply seam_neighbour D head (S:=S)
    · simpa only [P,form] using nd
    · simpa only [P,form] using law
  let Y : O := ⟨g.block y,y,List.mem_of_mem_head? (Option.mem_def.mpr first),rfl⟩
  let Dst : O := ⟨g.block d,d,List.mem_of_getLast? final,rfl⟩
  let anchor : O := if atH : g.block (H.f i)∈O then ⟨_,atH⟩ else Y
  have parts : ((K++[D.f 2,D.f 3,D.f 4])++R)=P := by simp [P]
  have nr := (List.nodup_append.mp (parts.symm ▸ nd)).2.1
  have lr := (List.chain'_append.mp (parts.symm ▸ law)).2.1
  letI := Fintype.ofFinite O
  haveI : Nontrivial O := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hi := C.card_le_univ
    have low := cycle.three_le_length
    omega)
  have noIso (v : O) : 1≤(A.neighborSet v).ncard := by
    obtain ⟨t,ne⟩ := exists_ne v
    obtain ⟨x,xin,xb⟩ := t.property
    obtain ⟨z,live,adj⟩ := occupied_block_neighbour g lr v.property ⟨x,xin,fun eqv=>ne (Subtype.ext (xb.symm.trans eqv))⟩
    exact (Set.ncard_pos (A.neighborSet v).toFinite).mpr ⟨⟨z,live⟩,adj⟩
  have off (v : O) (vy : v≠Y) (vd : v≠Dst) : 2≤(A.neighborSet v).ncard := by
    obtain ⟨a,b,ab,aa,bb,va,vb⟩ := occupied_block_two_neighbours g simple nr lr first final v.property
      (fun eqv=>vy (Subtype.ext eqv)) (fun eqv=>vd (Subtype.ext eqv))
    exact (Set.one_lt_ncard_iff (A.neighborSet v).toFinite).mpr ⟨⟨a,aa⟩,⟨b,bb⟩,va,vb,fun eqv=>ab (congrArg Subtype.val eqv)⟩
  have core (v : O) (vc : v∈C) : 2≤(A.neighborSet v).ncard := by
    have lower := Set.ncard_le_ncard (w.toSubgraph.neighborSet_subset v)
    rwa [cycle.ncard_neighborSet_toSubgraph_eq_two (List.mem_of_mem_tail (List.mem_toFinset.mp vc))] at lower
  have branches (v : O) (vc : v∈C) (vh : v≠anchor) (vy : v≠Y) : 3≤(A.neighborSet v).ncard := by
    have diff : v.val≠g.block (H.f i) := by
      intro eqv
      have atH : g.block (H.f i)∈O := eqv ▸ v.property
      exact vh (Subtype.ext (by simpa [anchor,atH] using eqv))
    have sy : v.val≠g.block (g.mate (D.f 4)) := fun eqv=>vy (Subtype.ext (eqv.trans (congrArg g.block seam.symm)))
    obtain ⟨F,ports⟩ := (on vc).2.2 diff sy
    let toBlock (j : Fin 3) : O := ⟨_,g.mate (F j),(ports j).2,rfl⟩
    have inj : Function.Injective toBlock := fun a b eqv=>F.injective (simple _ _ ((ports a).1.trans (ports b).1.symm)
      (congrArg Subtype.val eqv))
    have aj (j : Fin 3) : toBlock j ∈ A.neighborSet v := ⟨F j,(ports j).1,rfl⟩
    exact (Set.two_lt_ncard_iff (A.neighborSet v).toFinite).mpr ⟨_,_,_,aj 0,aj 1,aj 2,fun eqv=>(by decide : (0:Fin 3)≠1) (inj eqv),
      fun eqv=>(by decide : (0:Fin 3)≠2) (inj eqv),fun eqv=>(by decide : (1:Fin 3)≠2) (inj eqv)⟩
  have bound := (finite_branch_cycle_rank A C Y Dst anchor noIso off core branches).1
  exact ⟨_,w,cycle,len ▸ bound⟩

/-- Both the ambient and occupied girths bound the same witness cycle. -/
theorem adverse_tail_girth_bounds [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      2*Nat.card O+max g.quotientGraph.girth (g.quotientGraph.induce O).girth≤
        2*Nat.card (g.quotientGraph.induce O).edgeSet+3 := by
  intro P O nd law span safe
  rcases adverse_tail_cycle_rank G g simple rep H D center far outer K R head last nz nd law span safe with ok|⟨_,w,cy,bound⟩
  · exact .inl ok
  right
  let emb : g.quotientGraph.induce O ↪g g.quotientGraph := SimpleGraph.Embedding.induce O
  have localGirth := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk w cy
  have ambient := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk (w.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at ambient
  exact (Nat.add_le_add_left (max_le ambient localGirth) _).trans bound

/-- The ambient-girth estimate only requires the tail vertex and edge counts. -/
theorem adverse_tail_rank [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      2*Nat.card O+g.quotientGraph.girth≤2*Nat.card (g.quotientGraph.induce O).edgeSet+3 := by
  intro P O nd law span safe
  rcases adverse_tail_girth_bounds G g simple rep H D center far outer K R head last nz nd law span safe with ok|bound
  · exact .inl ok
  · exact .inr ((Nat.add_le_add_left (le_max_left _ _) _).trans bound)

/-- A sparse occupied tail with no triangle repairs the path even when triangles
are present elsewhere in the quotient. This includes acyclic tails and tails
whose unique cycle has length at least four. -/
theorem adverse_sparse_triangle_free_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O →
    (∀j,∀w : (g.quotientGraph.induce O).Walk j j,w.IsCycle → w.length≠3) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  intro P O nd law span safe sparse noTriangle
  rcases adverse_tail_cycle_rank G g simple rep H D center far outer K R head last nz nd law span safe with ok|⟨j,w,cy,bound⟩
  · exact ok
  · have minLen := cy.three_le_length
    have above := noTriangle j w cy
    change 2*Nat.card O+w.length≤2*Nat.card (g.quotientGraph.induce O).edgeSet+3 at bound
    omega

/-- A tail with smaller cycle rank than half the greater of the ambient
and occupied girths cannot support failure of the full protocol. -/
theorem adverse_tail_budget_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O <
      max g.quotientGraph.girth (g.quotientGraph.induce O).girth / 2 →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  intro P O nd law span safe short
  rcases adverse_tail_girth_bounds G g simple rep H D center far outer K R head last nz nd law span safe with ok|bound
  · exact ok
  · change 2*Nat.card O+max g.quotientGraph.girth (g.quotientGraph.induce O).girth≤2*Nat.card (g.quotientGraph.induce O).edgeSet+3 at bound
    omega

/-- If the occupied tail quotient has at most as many edges as vertices,
a quotient of girth at least four forces full repair at every order. -/
theorem adverse_unicyclic_tail_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (long : 4≤g.quotientGraph.girth)
    (sparse : Nat.card (g.quotientGraph.induce (tailOccupancy g R)).edgeSet≤Nat.card (tailOccupancy g R)) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  intro P nd law span safe
  rcases adverse_tail_rank G g simple rep H D center far outer K R head last nz nd law span safe with ok|rank
  · exact ok
  · omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_rank
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_unicyclic_tail_repairs
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_cycle_rank
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_girth_bounds
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_sparse_triangle_free_repairs
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_budget_repairs
