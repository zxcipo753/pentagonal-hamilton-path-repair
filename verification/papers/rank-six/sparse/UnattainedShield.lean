import InducedHexagon
import CyclePhysicalTurns
import CycleFlow

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.chosen_hop CubicTrap.PentagonFactor.hop_data
  CubicTrap.PentagonFactor.hop_mark CubicTrap.PentagonFactor.Hop
  CubicTrap.PentagonFactor.shield_lift_missing CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private slot_injective from CyclePhysicalTurns
open scoped Classical
variable {n : Nat} {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)

private theorem ordinary_side_mask {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    {b : Fin (n+3) → ι} (inj : Function.Injective b) (ordinary : ∀j, b j ≠ g.block f)
    {port : Fin (n+3) → α} (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1))
    (pair : ∀j, ∀{i},i∈shieldBlocks g f A → g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    {j k l t : Fin (n+3)} {Q : List α} (arrival : Arrived g f A b j Q)
    (choose : ∀i,i=b (j-1) ∨ i=b (j+1) → i=b k ∨ i=b l)
    (edge : ∀u,g.block u=b j → g.block (g.mate u)=b k → s(port t,g.mate (port t))=s(u,g.mate u)) :
    let x := sideMask g port Q
    MaskAt g f A b port k (Function.update x t (!x t)) ∧
      (SparseTerminal g f A a (b j) → x t=false) := by
  classical
  intro x
  rcases arrival with ⟨run,z,tz,bz⟩
  have away : g.block z≠g.block f := fun h=>ordinary j (bz.symm.trans h)
  obtain ⟨u,U,y,hop,bu,du,rt,ty,by'⟩ :=
    CubicTrap.PentagonFactor.chosen_hop simple nd law long absent stuck run tz away
      (fun i hi adj=> choose i (pair j hi (bz ▸ adj)))
  have eqv := edge u (bu.trans bz) du
  have fshow : ¬Uses Q u (g.mate u) → ¬Uses Q (port t) (g.mate (port t)) := by
    intro no h
    apply no
    change s(u,g.mate u)∈edges Q
    rw [←eqv]
    exact h
  constructor
  · refine ⟨U,⟨rt,y,ty,by'⟩,?_⟩
    funext i
    by_cases it : i=t
    · subst i
      have toggle := (CubicTrap.PentagonFactor.hop_mark hop).1 eqv
      simp [x,sideMask,toggle]
    · have neq : s(port i,g.mate (port i))≠s(u,g.mate u) :=
        fun h=>it (slot_injective g inj src dst (h.trans eqv.symm))
      have keep := (CubicTrap.PentagonFactor.hop_mark hop).2 neq
      simp [x,sideMask,it,keep]
  · intro sparse
    obtain ⟨V,quiet,cross⟩ := hop
    have rv := CubicTrap.PentagonFactor.shield_lift_missing absent (run.ordinary.trans quiet.root)
    have safe : ¬Uses A f (g.mate f) := fun h=>absent (uses_mem_right h)
    obtain ⟨_,_,_,_,no⟩ := sparse_cross_gain g nd law safe stuck root rv cross ((bu.trans bz).symm ▸ sparse)
    have nu : ¬Uses Q u (g.mate u) := by
      rw [← CubicTrap.PentagonFactor.mark_mem g,quiet.signature]
      exact no
    simp [x,sideMask,fshow nu]

/-- A trapped orbit supported on an ordinary induced cycle has no sparse block.
Two arcs leading to a chosen sparse block reach it with opposite side bits. -/
theorem ordinary_cycle_no_sparse {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    (b : Fin (n+3) → ι) (inj : Function.Injective b)
    (ordinary : ∀j,b j≠g.block f)
    (ring : ∀j,g.quotientGraph.Adj (b j) (b (j+1)))
    (pair : ∀j,∀{i},i∈shieldBlocks g f A → g.quotientGraph.Adj (b j) i →
      i=b (j-1) ∨ i=b (j+1))
    (start : b 1∈shieldBlocks g f A)
    (thin : SparseTerminal g f A a (b 0)) : False := by
  classical
  choose port src dst using ring
  let At := MaskAt g f A b port
  have moves (j : Fin (n+3)) (x : Mask n) (hx : At j x) :
      At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)) ∧
      (SparseTerminal g f A a (b j) → x j=false) := by
    obtain ⟨Q,aq,mask⟩ := hx
    subst x
    have plus := ordinary_side_mask g simple nd law long absent stuck root inj ordinary src dst pair
      (k:=j+1) (l:=j-1) (t:=j) aq (fun _ h=>h.symm) (by
        intro u bu du
        rw [simple _ _ ((src j).trans bu.symm) ((dst j).trans du.symm)])
    have minus := ordinary_side_mask g simple nd law long absent stuck root inj ordinary src dst pair
      (k:=j-1) (l:=j+1) (t:=j-1) aq (fun _ h=>h) (by
        intro u bu du
        have eqv := simple (port (j-1)) (g.mate u) ((src _).trans du.symm) (by
          rw [g.invol,dst,sub_add_cancel,bu])
        rw [eqv,g.invol,Sym2.eq_swap])
    exact ⟨plus.1,minus.1,plus.2⟩
  obtain ⟨Q,z,run,tip,loc⟩ := start
  have initial : ∃x, At 1 x := ⟨_,Q,⟨run,z,tip,loc⟩,rfl⟩
  obtain ⟨x,hx⟩ := initial
  obtain ⟨_,u,v,_,hu,hv,_,u0,_,v0,_⟩ := two_arc_masks At
    (fun j m hm _=>⟨(moves j m hm).1,(moves j m hm).2.1⟩) x hx
  have f0 := (moves 0 u hu).2.2 thin
  have g0 := (moves 0 v hv).2.2 thin
  rw [f0] at u0
  rw [g0] at v0
  cases h : x 0 <;> simp [h] at u0 v0

end CubicTrap.PentagonFactor.CycleFlow

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk
  CubicTrap.PentagonFactor.CrossedContacts.shortest_edges from LongTailEquality
variable {p : ℕ} [Fact p.Prime]

open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal

omit [Fact p.Prime] in
/-- The two fixed rim edges through port 2 already exclude its matching edge. -/
private theorem segment_edge_absent (r : ZMod p) (D : Rim (adj r) (mate r)) (f : Vertex p)
    (edge : mate r f = D.f 2) (K R : List (Vertex p)) (last : K.getLast? = some (D.f 1))
    (nd : (K ++ D.f 2 :: D.f 3 :: D.f 4 :: R).Nodup) :
    ¬ Uses (K ++ D.f 2 :: D.f 3 :: D.f 4 :: R) f (mate r f) := by
  intro use
  rw [edge] at use
  have usedNeighbour := (CubicTrap.Alternating.split_uses K (D.f 3::D.f 4::R) (D.f 2) f nd).mp (uses_symm use)
  have other (j : Fin 5) : D.f j ≠ f := by
    intro eqv
    have same := (CubicTrap.PentagonFactor.rim_blocks (frame r) D j).trans
      (CubicTrap.PentagonFactor.rim_blocks (frame r) D 2).symm
    rw [eqv,←edge] at same
    exact (frame r).outside f same.symm
  rcases usedNeighbour with l|t
  · exact other 1 (Option.some.inj (last.symm.trans l))
  · exact other 3 (Option.some.inj t)

/-- At rank at most six, every failed orbit attains the protected block. -/
theorem rank_six_unattained_shield_repairs (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    g.block (H.f i)∉S → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank miss
  by_contra bad
  let B := S \ {v | SparseTerminal g (H.f i) T (D.f 4) v}
  let β := Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  obtain ⟨girth,_,_,pack,outside⟩ := prime_adverse_rank_obstruction r ord H D center far outer K R head last nz
    nd law span safe bad
  have cap := outside miss
  change S.ncard + B.ncard + 2 ≤ 2*β at cap
  change S.ncard ≤ B.ncard + B.ncard.choose 2 at pack
  change g.quotientGraph.girth ≤ S.ncard at girth
  change β≤6 at rank
  have lower : 6≤g.quotientGraph.girth := by simpa [away,g] using contact_quotient_girth_floor r ord
  have small : S.ncard=6 := by
    by_cases low : B.ncard≤3
    · have few := (Nat.choose_le_choose 2 low).trans (show Nat.choose 3 2≤3 by decide)
      omega
    · omega
  obtain ⟨v,hv,thin⟩ : ∃v∈S,SparseTerminal g (H.f i) T (D.f 4) v := by
    by_contra! hn
    have eqv : B=S := by ext x; exact ⟨fun hx=>hx.1,fun hx=>⟨hx,hn x hx⟩⟩
    rw [eqv] at cap
    omega
  obtain ⟨stuck,_,⟨a,w,c⟩,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  obtain ⟨b,inj,b0,inc,ring,pair,_⟩ : ∃ b : Fin 6 → Block p, Function.Injective b ∧ b 0=v ∧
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
    apply induced_hexagon_coordinates g.quotientGraph S hv walk cv len verts
    intro x hx y hy edge
    exact CubicTrap.PentagonFactor.CrossedContacts.shortest_edges g.quotientGraph walk cv (by omega)
      (List.mem_of_mem_tail ((verts x).mp hx)) ((verts y).mp hy) edge

  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : mate r (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  exact ordinary_cycle_no_sparse (n:=3) g (simple_ports r ord) nt lt long absent stuck
    (show T.head?=some (D.f 4) from rfl) b inj
    (fun j h=>miss (h ▸ inc j)) ring (fun j {_} hx=>pair j _ hx) (inc 1) (b0 ▸ thin)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_unattained_shield_repairs
