import UnattainedShield
import AdverseWeightGeneral
import HaarSparsePacking

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.hop_data CubicTrap.PentagonFactor.Hop
  CubicTrap.PentagonFactor.hop_mark CubicTrap.PentagonFactor.shield_lift_missing
  from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private segment_edge_absent from UnattainedShield
variable {p : ℕ} [Fact p.Prime]

/-- Four distinct monochromatic pairs in a four-element set force all four
elements to have the same colour. -/
private theorem four_pairs_one_shore {V C : Type} [DecidableEq V] [Fintype C]
    (D : Finset V) (colour : V → Bool) (q : C → Finset V)
    (inj : Function.Injective q) (sc : Fintype.card C=4) (sd : D.card=4)
    (pairs : ∀ i,q i ∈ D.powersetCard 2)
    (mono : ∀ i,∀x∈q i,∀y∈q i,colour x=colour y) :
    ∀ x∈D, ∀ y∈D, colour x=colour y := by
  classical
  let L := D.filter (fun x=>colour x=true)
  let R := D.filter (fun x=>¬colour x=true)
  let E := Finset.univ.image q
  have ec : E.card=4 := by simp [E,Finset.card_image_of_injective _ inj,sc]
  have sub : E ⊆ L.powersetCard 2 ∪ R.powersetCard 2 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨isin,two⟩ := Finset.mem_powersetCard.mp (pairs i)
    obtain ⟨z,hz⟩ : (q i).Nonempty := Finset.card_pos.mp (by omega)
    by_cases side : colour z=true
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨fun x hx=>Finset.mem_filter.mpr ⟨isin hx,(mono i x hx z hz).trans side⟩,two⟩)
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨fun x hx=>Finset.mem_filter.mpr ⟨isin hx,fun yes=>side ((mono i z hz x hx).trans yes)⟩,two⟩)
  have cb := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [ec,Finset.card_powersetCard,Finset.card_powersetCard] at cb
  have count : L.card+R.card=4 := (Finset.filter_card_add_filter_neg_card_eq_card (s:=D) (fun x=>colour x=true)).trans sd
  have alt : L.card=0 ∨ R.card=0 := by
    have arith : ∀a b : Fin 5, a.val+b.val=4 → 4≤a.val.choose 2+b.val.choose 2 → a.val=0 ∨ b.val=0 := by decide
    exact arith ⟨L.card,by omega⟩ ⟨R.card,by omega⟩ count cb
  intro x hx y hy
  rcases alt with zero|zero
  · have neg (v) (hv : v∈D) : colour v=false := by
      cases h : colour v with
      | false => rfl
      | true => have mem : v∈L := Finset.mem_filter.mpr ⟨hv,h⟩
                have := Finset.card_pos.mpr ⟨v,mem⟩; omega
    exact (neg x hx).trans (neg y hy).symm
  · have pos (v) (hv : v∈D) : colour v=true := by
      apply Classical.byContradiction
      intro no
      have mem : v∈R := Finset.mem_filter.mpr ⟨hv,no⟩
      have := Finset.card_pos.mpr ⟨v,mem⟩; omega
    exact (pos x hx).trans (pos y hy).symm

/-- A matching-gain pivot arrives at an ordinary nonsparse or protected block.
Reversibility rules out a sparse destination. -/
private theorem gain_dest_not_sparse {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)
    {A Q U : List α} {f a z u : α} (nd : A.Nodup) (law : EdgeChain e A)
    (root : A.head?=some a) (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A)
    (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z) (gain : GainDeparture g Q U u) :
    g.block u=g.block z ∧ g.block (g.mate u)∈shieldBlocks g f A ∧
    ¬SparseTerminal g f A a (g.block (g.mate u)) := by
  classical
  obtain ⟨V,quiet,cross,no⟩ := gain
  have hop : CubicTrap.PentagonFactor.Hop g Q U u := ⟨V,quiet,cross⟩
  obtain ⟨src,rt,y,last,dst⟩ := CubicTrap.PentagonFactor.hop_data absent law run tip hop
  refine ⟨src,⟨U,y,rt,last,dst⟩,?_⟩
  intro thin
  have rv := CubicTrap.PentagonFactor.shield_lift_missing absent (run.ordinary.trans quiet.root)
  have lv := reach_path g.symm law rv.ordinary.reach
  have safe : ¬Uses A f (g.mate f) := fun h=>absent (uses_mem_right h)
  obtain ⟨_,_,_,eqv,_⟩ := sparse_cross_gain g nd law safe stuck root rt (cross.flip lv) thin
  rcases cross.kind with ⟨_,_,_,eqv',_⟩|⟨_,_,_,eqv',fresh⟩
  · have h₁ := congrArg Multiset.card eqv
    have h₂ := congrArg Multiset.card eqv'
    simp only [Multiset.card_add,Multiset.card_singleton] at h₁ h₂
    omega
  · have before : s(u,g.mate u)∈matchingEdges g.mate V := by
      rw [eqv',g.invol,Sym2.eq_swap]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
    rw [←quiet.signature] at before
    exact no ((Multiset.mem_filter.mp before).1)

theorem rank_six_at_most_seven_all_primes (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P → S.ncard≤7 := by
  classical
  intro g P O T S nd law span rank bad
  by_contra! many
  let sp := SparseTerminal g (H.f i) T (D.f 4)
  let B := S \ {v | sp v}
  let C := S ∩ {v | sp v}
  let F := g.block (H.f i)
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  obtain ⟨_,_,cap,pack,_⟩ := prime_adverse_rank_obstruction r ord H D center far outer K R head last nz nd law span safe bad
  change S.ncard+B.ncard ≤ 2*(Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O) at cap
  change S.ncard ≤ B.ncard+B.ncard.choose 2 at pack
  have four : 4≤B.ncard := by
    by_contra! low
    have h := (Nat.choose_le_choose 2 (show B.ncard≤3 by omega)).trans (show Nat.choose 3 2≤3 by decide)
    omega
  have sb : B.ncard=4 := by omega
  have s8 : S.ncard=8 := by omega
  have part := Set.ncard_union_eq (s:=C) (t:=B) (by
    apply Set.disjoint_left.mpr
    intro x cx bx; exact bx.2 cx.2)
  have join : C ∪ B=S := by ext x; simp [C,B]
  rw [join,s8,sb] at part
  have sc : C.ncard=4 := by omega
  have shield : F∈S := by
    by_contra miss
    exact bad (rank_six_unattained_shield_repairs r ord away H D center far outer K R head last nz nd law span rank miss)
  have nF : ¬sp F := by rintro ⟨_,_,_,off,_⟩; exact off rfl
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : mate r (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  obtain ⟨stuck,whole,_,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  obtain ⟨q,inj,pairs⟩ := sparse_pair_assignment r ord nt lt long absent stuck
    (show T.head?=some (D.f 4) from rfl)
  have hyp : ∀i : C, q i∈B.toFinset.powersetCard 2 := fun i=>(pairs i).1
  have mono (i : C) (x) (hx : x∈q i) (y) (hy : y∈q i) : x.1=y.1 := by
    obtain ⟨u,v,_,_,_,eqv⟩ := (pairs i).2
    rw [eqv] at hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rfl
  have same := four_pairs_one_shore B.toFinset Prod.fst q inj
    (by rw [←Nat.card_eq_fintype_card]; exact sc) ((Set.ncard_eq_toFinset_card' B).symm.trans sb) hyp mono
  have ecap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O+5 := by omega
  obtain ⟨inc,W,capW,deg,one,_⟩ := adverse_weight_budget_general 5 (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad ecap
  have noHole : h∉T := fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  have heavy (v) (vb : v∈B) (neq : v≠F) : 3≤W v := by
    obtain ⟨P,z,run,tip,loc⟩ := vb.1
    have saturated : ∀u,g.block u=v → g.mate u∈T := by
      intro u bu
      apply Classical.byContradiction
      intro lost
      have ext := (whole v vb.1).1
      have off : g.block (D.f 4)≠g.block z := by
        intro eqv
        exact ext ((loc.symm.trans eqv.symm).trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
      obtain ⟨U,w,gain⟩ := ordinary_nonsaturated_gain g nt lt absent stuck rfl run tip off
        (fun eqv=>neq (loc.symm.trans eqv)) noHole (fun u inZ nh=>List.mem_cons_of_mem _ ((whole v vb.1).2 _ (inZ.trans loc) nh)) ⟨u,bu.trans loc.symm,lost⟩
      obtain ⟨src,mem,notSparse⟩ := gain_dest_not_sparse g nt lt rfl absent stuck run tip gain
      have wb : g.block (g.mate w)∈B := ⟨mem,notSparse⟩
      have eqv := same v (Set.mem_toFinset.mpr vb) _ (Set.mem_toFinset.mpr wb)
      have left := congrArg Prod.fst (src.trans loc)
      change w.1.1=v.1 at left
      change v.1= !w.1.1 at eqv
      rw [←left] at eqv
      have noSelf : ∀ b : Bool,b≠ !b := by decide
      exact noSelf _ eqv
    let Bv := frameRim g z
    have atB : g.block (Bv.f 0)=v := by simpa [Bv,frameRim,CubicTrap.PentEscape.listing] using loc
    let bounded := CubicTrap.PentagonFactor.ShieldPort.resident_degree g (simple_ports r ord) R (D.f 4) ⟨v,inc vb.1⟩ Bv atB
      Finset.univ (fun j _=>saturated _ ((CubicTrap.PentagonFactor.rim_blocks g Bv j).trans atB))
    have all5 : (Finset.univ : Finset (Fin 5)).card=5 := by decide
    have bound := bounded.trans_eq (deg ⟨v,inc vb.1⟩).symm
    change (Finset.univ : Finset (Fin 5)).card ≤ W v + 2 at bound
    omega
  let A := B.toFinset.erase F
  have fb : F∈B.toFinset := Set.mem_toFinset.mpr ⟨shield,nF⟩
  have ca : A.card=3 := by rw [show A = B.toFinset.erase F from rfl,Finset.card_erase_of_mem fb,←Set.ncard_eq_toFinset_card',sb]
  have cc : C.toFinset.card=4 := (Set.ncard_eq_toFinset_card' C).symm.trans sc
  have dis : Disjoint A C.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v ha hc
    exact (Set.mem_toFinset.mp (Finset.mem_erase.mp ha).2).2 (Set.mem_toFinset.mp hc).2
  have a3 : ∑ _ ∈ A,3 ≤ ∑ v ∈ A,W v := Finset.sum_le_sum (fun v hv=>heavy v
    (Set.mem_toFinset.mp (Finset.mem_erase.mp hv).2) (Finset.mem_erase.mp hv).1)
  have c1 : ∑ _ ∈ C.toFinset,1 ≤ ∑ v ∈ C.toFinset,W v := Finset.sum_le_sum (fun v hv=>one v
    (Set.mem_toFinset.mp hv).1 (fun eqv=>nF ((show v=F from eqv) ▸ (show sp v from (Set.mem_toFinset.mp hv).2))))
  have bw := capW (A ∪ C.toFinset)
  rw [Finset.sum_union dis] at bw
  simp [ca,cc] at a3 c1
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_at_most_seven_all_primes
