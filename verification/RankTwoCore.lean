import AdverseTailRank

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

private theorem indicator_sum_eq {V : Type} [Fintype V] [DecidableEq V]
    (a : V) : (∑ v : V, if v=a then 1 else 0 : ℕ)=1 := by simp

/-- Tightness of the degree sum when the occupied quotient has at most two
independent cycles and an attainable cycle has length at least four. -/
theorem tight_square_degrees {V ι : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (tag : V → ι) (inj : Function.Injective tag) (C : Finset V) (y : V) (h : ι)
    (four : 4≤C.card) (budget : Nat.card G.edgeSet≤Nat.card V+1)
    (one : ∀v,1≤(G.neighborSet v).ncard)
    (two : ∀v,v≠y → 2≤(G.neighborSet v).ncard)
    (circle : ∀v∈C,2≤(G.neighborSet v).ncard)
    (three : ∀v∈C,tag v≠h → v≠y → 3≤(G.neighborSet v).ncard) :
    C.card=4 ∧ ∃a∈C,tag a=h ∧ a≠y ∧ ∀v,
      (G.neighborSet v).ncard+(if v=y then 1 else 0)+(if v=a then 1 else 0)=
        2+(if v∈C then 1 else 0) := by
  classical
  letI := Fintype.ofFinite V
  have deg (v) : (G.neighborSet v).ncard=G.degree v := Set.ncard_eq_toFinset_card' _
  simp_rw [deg] at one two circle three
  have eBound : G.edgeFinset.card≤Fintype.card V+1 := by simpa [Nat.card_eq_fintype_card] using budget
  have count : (∑v : V, if v∈C then 1 else 0 : ℕ)=C.card := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]; simp
  let want (v : V) := 2+(if v∈C then 1 else 0 : ℕ)
  have sumWant : ∑v : V,want v=2*Fintype.card V+C.card := by
    simp [want,Finset.sum_add_distrib,count,Nat.mul_comm]
  by_cases hit : ∃a∈C,tag a=h
  · obtain ⟨a,ac,ah⟩ := hit
    let pay (v : V) := G.degree v+(if v=y then 1 else 0)+(if v=a then 1 else 0)
    have sumPay : ∑v : V,pay v=2*G.edgeFinset.card+2 := by
      simp [pay,Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges]
    have low (v : V) : want v≤pay v := by
      have hi (hc : v∈C) (ha : v≠a) (hy : v≠y) := three v hc (fun eqv=>ha (inj (eqv.trans ah.symm))) hy
      have mi := circle v
      have off := two v
      have lo := one v
      dsimp only [want,pay]
      split_ifs <;> first
        | (have bound := hi (by assumption) (by assumption) (by assumption); omega)
        | (have bound := mi (by assumption); omega)
        | (have bound := off (by assumption); omega)
        | omega
    have sumLow := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun v _=>low v)
    rw [sumWant,sumPay] at sumLow
    have eqp (v : V) : pay v=want v := by
      have totals : (∑u : V,want u)=(∑u : V,pay u) := by rw [sumWant,sumPay]; omega
      exact ((Finset.sum_eq_sum_iff_of_le (s:=(Finset.univ : Finset V)) (fun u _=>low u)).mp totals v (Finset.mem_univ _)).symm
    have ay : a≠y := by
      rintro rfl
      have same := eqp a
      have lo := circle a ac
      simp only [pay,want,if_pos rfl,if_pos ac] at same
      change 2≤G.degree a at lo
      change G.degree a+1+1=2+1 at same
      omega
    refine ⟨by omega,a,ac,ah,ay,fun v=>?_⟩
    rw [deg]; exact eqp v
  · have low (v : V) : want v≤G.degree v+(if v=y then 1 else 0) := by
      have hi (hc : v∈C) (hy : v≠y) := three v hc (fun eqv=>hit ⟨v,hc,eqv⟩) hy
      have mi := circle v
      have off := two v
      have lo := one v
      dsimp only [want]
      split_ifs <;> first
        | (have bound := hi (by assumption) (by assumption); omega)
        | (have bound := mi (by assumption); omega)
        | (have bound := off (by assumption); omega)
        | omega
    have lt := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun v _=>low v)
    rw [sumWant,Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges,indicator_sum_eq] at lt
    omega

/-- Rooted preparations vary the far end while keeping the unique seam crossing.
Only the seam-neighbour block can have degree one in the strict tail. -/
theorem movable_end_degree [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) (D : Rim e g.mate)
    {R : List α} {f : α} (nd : (D.f 4::R).Nodup) (law : EdgeChain e (D.f 4::R))
    (noThree : D.f 3∉R) (noZero : D.f 0∉R) (nz : R≠[])
    (flex : ∀b,∃c∈shieldBlocks g f (D.f 4::R),c≠b)
    (v : tailOccupancy g R) (vy : v.val≠g.block (g.mate (D.f 4))) :
    2≤((g.quotientGraph.induce (tailOccupancy g R)).neighborSet v).ncard := by
  classical
  obtain ⟨_,⟨U,d,run,tip,rfl⟩,vd⟩ := flex v.val
  obtain ⟨S,rfl⟩ := List.head?_eq_some_iff.mp (run.ordinary.head.trans rfl)
  have pm := (reach_perm run.ordinary.reach).cons_inv
  have l := reach_path g.symm law run.ordinary.reach
  have sn : S≠[] := fun nil=>nz (List.perm_nil.mp (nil ▸ pm.symm))
  cases S with
  | nil => contradiction
  | cons a T =>
    have outside : a∈R := pm.mem_iff.mp (List.Mem.head _)
    have seam : a=g.mate (D.f 4) := by
      rcases (D.adj 4 a).mp (List.chain'_cons.mp l).1 with aa|aa|aa
      · exact (noThree (aa ▸ outside)).elim
      · exact (noZero (aa ▸ outside)).elim
      · exact aa
    have last : (a::T).getLast?=some d := by simpa [List.getLast?_cons] using tip
    obtain ⟨t,tm,tb⟩ := v.property
    obtain ⟨b,c,ne,⟨s,sm,sb⟩,⟨u,um,ub⟩,eb,ec⟩ := occupied_block_two_neighbours g simple
      (pm.nodup_iff.mpr nd.tail) (List.chain'_cons.mp l).2 (show (a::T).head?=some a from rfl)
      last ⟨t,pm.mem_iff.mpr tm,tb⟩ (seam.symm ▸ vy) (Ne.symm vd)
    let b' : tailOccupancy g R := ⟨b,s,pm.mem_iff.mp sm,sb⟩
    let c' : tailOccupancy g R := ⟨c,u,pm.mem_iff.mp um,ub⟩
    exact (Set.one_lt_ncard_iff ((g.quotientGraph.induce _).neighborSet v).toFinite).mpr
      ⟨b',c',eb,ec,fun eqv=>ne (congrArg Subtype.val eqv)⟩

open private CubicTrap.PentagonFactor.ShieldPort.live_in_block CubicTrap.PentagonFactor.ShieldPort.seam_neighbour from AdverseTailRank
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality

/-- A failing bicyclic adverse tail contains an attainable square through the
shield block. Its degree distribution is determined by the square and the seam. -/
theorem adverse_rank_two_square [DecidableEq α] [DecidableEq ι] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (girth : 4≤g.quotientGraph.girth) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+1 →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      ∃j,∃w : (g.quotientGraph.induce O).Walk j j,w.IsCycle ∧
        w.length=4 ∧ (∀v : O,v.val∈shieldBlocks g (H.f i) (D.f 4::R) ↔ v∈w.support.tail) ∧
        ∃a∈w.support.tail,a.val=g.block (H.f i) ∧ a.val≠g.block (g.mate (D.f 4)) ∧
          ∀v : O, ((g.quotientGraph.induce O).neighborSet v).ncard+
            (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)+
            (if v=a then 1 else 0)=2+(if v∈w.support.tail then 1 else 0) := by
  classical
  intro P O nd law span safe budget
  by_cases done : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P
  · exact .inl done
  right
  obtain ⟨_,_,⟨j,c,cy⟩,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe done
  have eb := (adverse_attainable_region G g simple rep H D center far outer K R head last nz nd law span safe).resolve_left done
  let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
  have inclusion : E⊆O := by
    intro b hb
    obtain ⟨x,xb,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g b h
    exact ⟨x,hb.2.1 x xb live,xb⟩
  let A := g.quotientGraph.induce O
  let B := shieldBlocks g (H.f i) (D.f 4::R)
  let emb := g.quotientGraph.induceHomOfLE (show B⊆O from fun b hb=>inclusion (eb hb))
  let w : A.Walk (emb j) (emb j) := c.map emb.toHom
  have cycle : w.IsCycle := cy.map emb.injective
  let C := w.support.tail.toFinset
  have len : C.card=w.length := by
    rw [show C=w.support.tail.toFinset from rfl,List.toFinset_card_of_nodup cycle.support_nodup,
      List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel]
  have reached {b : O} (mem : b∈C) : b.val∈B := by
    have hmem := List.mem_of_mem_tail (List.mem_toFinset.mp mem)
    change b∈(c.map emb.toHom).support at hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hmem
    exact u.property
  let y := R.head nz
  have first : R.head?=some y := List.head?_eq_head nz
  have seam : y=g.mate (D.f 4) := by
    obtain ⟨S,form⟩ := List.head?_eq_some_iff.mp first
    apply CubicTrap.PentagonFactor.ShieldPort.seam_neighbour D head (S:=S)
    · simpa only [P,form] using nd
    · simpa only [P,form] using law
  let Y : O := ⟨g.block y,y,List.mem_of_mem_head? (Option.mem_def.mpr first),rfl⟩
  have parts : ((K++[D.f 2,D.f 3,D.f 4])++R)=P := by simp [P]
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
  have nontriv : Nontrivial B := by
    letI := Fintype.ofFinite B
    apply Fintype.one_lt_card_iff_nontrivial.mp
    have hi := cy.support_nodup.length_le_card
    have lo := cy.three_le_length
    simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at hi
    change c.length≤Fintype.card B at hi
    omega
  have flex (b : ι) : ∃v∈B,v≠b := by
    by_cases jb : j.val=b
    · obtain ⟨k,nk⟩ := exists_ne (j : B)
      exact ⟨k.val,k.property,fun eqv=>nk (Subtype.ext (eqv.trans jb.symm))⟩
    · exact ⟨j.val,j.property,jb⟩
  have off (v : O) (vy : v≠Y) : 2≤(A.neighborSet v).ncard := by
    have seq : (K++[D.f 2,D.f 3])++D.f 4::R=P := by simp [P]
    have dis := (List.nodup_append.mp (parts.symm ▸ nd)).2.2
    apply movable_end_degree g simple D (f:=H.f i)
      (List.nodup_append.mp (seq.symm ▸ nd)).2.1 (List.chain'_append.mp (seq.symm ▸ law)).2.1
      (fun mem=>dis (show D.f 3∈K++[D.f 2,D.f 3,D.f 4] by simp) mem)
      (fun mem=>dis (List.mem_append_left _ (List.mem_of_mem_head? (Option.mem_def.mpr head))) mem)
      nz flex v
    exact fun eqv=>vy (Subtype.ext (eqv.trans (congrArg g.block seam.symm)))
  have core (v : O) (vc : v∈C) : 2≤(A.neighborSet v).ncard := by
    have lower := Set.ncard_le_ncard (w.toSubgraph.neighborSet_subset v)
    rwa [cycle.ncard_neighborSet_toSubgraph_eq_two (List.mem_of_mem_tail (List.mem_toFinset.mp vc))] at lower
  have many (v : O) (vb : v.val∈B) (vh : v.val≠g.block (H.f i)) (vy : v≠Y) : 3≤(A.neighborSet v).ncard := by
    have sy : v.val≠g.block (g.mate (D.f 4)) := fun eqv=>vy (Subtype.ext (eqv.trans (congrArg g.block seam.symm)))
    obtain ⟨F,ports⟩ := (eb vb).2.2 vh sy
    let toBlock (j : Fin 3) : O := ⟨_,g.mate (F j),(ports j).2,rfl⟩
    have inj : Function.Injective toBlock := fun a b eqv=>F.injective (simple _ _ ((ports a).1.trans (ports b).1.symm)
      (congrArg Subtype.val eqv))
    have aj (j : Fin 3) : toBlock j ∈ A.neighborSet v := ⟨F j,(ports j).1,rfl⟩
    exact (Set.two_lt_ncard_iff (A.neighborSet v).toFinite).mpr ⟨_,_,_,aj 0,aj 1,aj 2,fun eqv=>(by decide : (0:Fin 3)≠1) (inj eqv),
      fun eqv=>(by decide : (0:Fin 3)≠2) (inj eqv),fun eqv=>(by decide : (1:Fin 3)≠2) (inj eqv)⟩
  let incl : A ↪g g.quotientGraph := SimpleGraph.Embedding.induce O
  have lg := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk (w.map incl.toHom) (cycle.map incl.injective)
  rw [SimpleGraph.Walk.length_map,←len] at lg
  obtain ⟨n,anchor,hit,ah,ay,degree⟩ := tight_square_degrees A Subtype.val Subtype.val_injective
    C Y (g.block (H.f i)) (girth.trans lg) budget noIso off core (fun v vc=>many v (reached vc))
  have valY : Y.val=g.block (g.mate (D.f 4)) := congrArg g.block seam
  have supply := (adverse_attainable_ports G g simple rep H D center far outer K R head last nz nd law span safe).resolve_left done
  have twoResident (v : O) (vb : v.val∈B) (vh : v.val≠g.block (H.f i)) : 2≤(A.neighborSet v).ncard := by
    obtain ⟨F,ports⟩ := supply _ vb vh
    let good (j : Fin 3) := g.mate (F j)∈R
    have atMostOne {j k : Fin 3} (aj : ¬good j) (ak : ¬good k) : j=k := by
      have ej := (List.mem_cons.mp (ports j).2).resolve_right aj
      have ek := (List.mem_cons.mp (ports k).2).resolve_right ak
      exact F.injective ((g.invol _).symm.trans ((congrArg g.mate (ej.trans ek.symm)).trans (g.invol _)))
    have pair : ∃a b : Fin 3,a≠b ∧ good a ∧ good b := by
      by_cases p : good 0 <;> by_cases q : good 1 <;> by_cases r : good 2
      all_goals first | exact ⟨0,1,by decide,p,q⟩ | exact ⟨0,2,by decide,p,r⟩ |
        exact ⟨1,2,by decide,q,r⟩ | exact ((by decide : (0:Fin 3)≠1) (atMostOne p q)).elim |
        exact ((by decide : (0:Fin 3)≠2) (atMostOne p r)).elim | exact ((by decide : (1:Fin 3)≠2) (atMostOne q r)).elim
    obtain ⟨a,b,ab,ar,br⟩ := pair
    let a' : O := ⟨_,g.mate (F a),ar,rfl⟩
    let b' : O := ⟨_,g.mate (F b),br,rfl⟩
    exact (Set.one_lt_ncard_iff (A.neighborSet v).toFinite).mpr
      ⟨a',b',⟨F a,(ports a).1,rfl⟩,⟨F b,(ports b).1,rfl⟩,fun eqv=>ab (F.injective
        (simple _ _ ((ports a).1.trans (ports b).1.symm) (congrArg Subtype.val eqv)))⟩
  have exactReach (v : O) : v.val∈B ↔ v∈w.support.tail := by
    refine ⟨fun vb=>List.mem_toFinset.mp ?_,fun vc=>reached (List.mem_toFinset.mpr vc)⟩
    change v∈C
    by_contra absent
    have va : v≠anchor := fun eqv=>absent (eqv ▸ hit)
    have vh : v.val≠g.block (H.f i) := fun eqv=>va (Subtype.ext (eqv.trans ah.symm))
    have form := degree v
    simp only [if_neg va,if_neg absent,Nat.add_zero] at form
    by_cases vy : v=Y
    · rw [if_pos vy] at form
      have lo := twoResident v vb vh
      omega
    · rw [if_neg vy] at form
      have lo := many v vb vh vy
      omega
  refine ⟨_,w,cycle,len ▸ n,exactReach,anchor,
    List.mem_toFinset.mp hit,ah,fun eqv=>ay (Subtype.ext (eqv.trans valY.symm)),?_⟩
  intro v
  have key : (v.val=g.block (g.mate (D.f 4))) ↔ v=Y := ⟨fun eqv=>Subtype.ext (eqv.trans valY.symm),fun eqv=>eqv ▸ valY⟩
  simpa only [key,C,List.mem_toFinset] using degree v

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_rank_two_square
