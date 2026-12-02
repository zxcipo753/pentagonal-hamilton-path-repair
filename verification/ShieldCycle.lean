import ShieldDepartures
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open scoped BigOperators
variable {α ι : Type} {e : α → α → Bool}

private abbrev DoubleNbr {V : Type} (G : SimpleGraph V) (i : V) := ∃j k, j≠k ∧ G.Adj i j ∧ G.Adj i k

/-- A finite graph with degree at least one everywhere and at least two
except possibly at one vertex cannot be a forest. -/
private theorem one_leaf_cycle {V : Type} [Finite V] (G : SimpleGraph V) (v₀ : V)
    (one : ∀i, ∃j,G.Adj i j) (unique : ∀i j, ¬DoubleNbr G i → ¬DoubleNbr G j → i=j) :
    ∃v, G.Reachable v₀ v ∧ ∃w : G.Walk v v,w.IsCycle := by
  classical
  let c := G.connectedComponentMk v₀
  let H := G.induce c.supp
  letI := Fintype.ofFinite c.supp
  have root : v₀∈c.supp := rfl
  have excep : ∃w : c.supp, ∀a : c.supp, a≠w → DoubleNbr G a.val := by
    by_cases allGood : ∀a : c.supp, DoubleNbr G a.val
    · exact ⟨⟨v₀,root⟩,fun i _ => allGood i⟩
    push_neg at allGood
    obtain ⟨w,hw⟩ := allGood
    exact ⟨w, fun a diff => by
      by_contra bad
      exact diff (Subtype.ext (unique _ _ bad hw))⟩
  obtain ⟨exception,rest⟩ := excep
  have lower (w : c.supp) : 2 ≤ H.degree w + (if w=exception then 1 else 0) := by
    by_cases eqv : w=exception
    · obtain ⟨j,edge⟩ := one w
      have member : (⟨j,(c.mem_supp_congr_adj edge).mp w.property⟩ : c.supp) ∈ H.neighborFinset w :=
        (H.mem_neighborFinset ..).mpr edge
      have pos := Finset.card_pos.mpr ⟨_,member⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at pos
      simp [eqv] at pos ⊢
      omega
    · obtain ⟨j,k,jk,ja,ka⟩ := rest w eqv
      let j' : c.supp := ⟨j,(c.mem_supp_congr_adj ja).mp w.property⟩
      let k' : c.supp := ⟨k,(c.mem_supp_congr_adj ka).mp w.property⟩
      rw [if_neg eqv,Nat.add_zero,←SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.one_lt_card_iff.mpr ⟨j',k',(H.mem_neighborFinset ..).mpr ja,(H.mem_neighborFinset ..).mpr ka,
        fun h => jk (congrArg Subtype.val h)⟩
  by_contra none
  have tree : H.IsTree := by
    refine ⟨c.connected_induce_supp,?_⟩
    intro w t ht
    let emb : H ↪g G := SimpleGraph.Embedding.induce c.supp
    exact none ⟨_,(c.connected_induce_supp.preconnected (⟨v₀,root⟩ : c.supp) w).map emb.toHom, t.map emb.toHom,ht.map emb.injective⟩
  have a := tree.card_edgeFinset
  have b := H.sum_degrees_eq_twice_card_edges
  have d := Finset.sum_le_sum (s := (Finset.univ : Finset c.supp)) (fun i _ => lower i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at d
  have bonus : (∑ w : c.supp, if w=exception then 1 else 0 : ℕ)=1 := by simp
  rw [bonus] at d
  omega

private theorem boundary_defect (g : Frame α ι e) (simple : g.simplePorts) {P : List α}
    (f : α) (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f))
    (stuck : ¬ShieldGrowth g f P) (i : shieldBlocks g f P) :
    let S:=shieldBlocks g f P
    let H:=g.quotientGraph.induce S
    (∃j,H.Adj i j) ∧ (¬DoubleNbr H i →
      (i.val=g.block f ∧ g.block (g.mate f)∉S) ∨ (i.val=g.block (g.mate f) ∧ g.block f∉S)) := by
  classical
  let S:=shieldBlocks g f P
  let H:=g.quotientGraph.induce S
  obtain ⟨u,v,ne,bu,bv,ru,rv⟩ := shield_departures g f nd leg long safe stuck i
  have dif : g.block (g.mate u)≠g.block (g.mate v) :=
    fun h => ne (simple _ _ (bu.trans bv.symm) h)
  have ex {x} (bx : g.block x=i.val) (inside : g.block (g.mate x)∈S) :
      H.Adj i ⟨_,inside⟩ := ⟨x,bx,rfl⟩
  have miss {x} (bx : g.block x=i.val) (absent : g.block (g.mate x)∉S)
      (flag : s(f,g.mate f)=s(x,g.mate x)) :
      (i.val=g.block f ∧ g.block (g.mate f)∉S) ∨ (i.val=g.block (g.mate f) ∧ g.block f∉S) := by
    rcases Sym2.eq_iff.mp flag with l|r
    · exact .inl ⟨bx.symm.trans (congrArg g.block l.1.symm),l.2.symm ▸ absent⟩
    · exact .inr ⟨bx.symm.trans (congrArg g.block r.2.symm),r.1.symm ▸ absent⟩
  by_cases mu : g.block (g.mate u)∈S
  · refine ⟨⟨_,ex bu mu⟩,?_⟩
    by_cases mv : g.block (g.mate v)∈S
    · exact fun no => False.elim (no ⟨_,_,fun eqv => dif (congrArg Subtype.val eqv),ex bu mu,ex bv mv⟩)
    · exact fun _ => miss bv mv (rv.resolve_left mv)
  · obtain mm := miss bu mu (ru.resolve_left mu)
    have mv : g.block (g.mate v)∈S := by
      by_contra absent
      rcases Sym2.eq_iff.mp ((ru.resolve_left mu).symm.trans (rv.resolve_left absent)) with eqv|eqv
      · exact ne eqv.1
      · exact g.outside v ((congrArg g.block eqv.1.symm).trans (bu.trans bv.symm))
    exact ⟨⟨_,ex bv mv⟩, fun _ => mm⟩

/-- Each component of the protected endpoint support contains a cycle whenever
the moving tip cannot grow. The connecting walk is in the same induced graph. -/
theorem cycle_from_attained_block [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) (f : α)
    {P : List α} (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length)
    (safe : ¬Uses P f (g.mate f)) (grow : ¬ShieldGrowth g f P) (root : shieldBlocks g f P) :
    let H := g.quotientGraph.induce (shieldBlocks g f P)
    ∃i, H.Reachable root i ∧ ∃w : H.Walk i i, w.IsCycle := by
  classical
  let S:=shieldBlocks g f P
  let H:=g.quotientGraph.induce S
  have bd (i:S) := boundary_defect g simple f nd leg long safe grow i
  exact one_leaf_cycle H root (fun i => (bd i).1) (by
    intro i j ni nj
    apply Subtype.ext
    rcases (bd i).2 ni with a|a <;> rcases (bd j).2 nj with b|b
    · exact a.1.trans b.1.symm
    · exact False.elim (a.2 (b.1 ▸ j.property))
    · exact False.elim (a.2 (b.1 ▸ j.property))
    · exact a.1.trans b.1.symm)

theorem protected_quotient_cycle [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) (f : α)
    {P : List α} (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f)) :
    ShieldGrowth g f P ∨
      (∃i, ∃w : (g.quotientGraph.induce (shieldBlocks g f P)).Walk i i,w.IsCycle) ∧
      g.quotientGraph.girth≤Nat.card (shieldBlocks g f P) := by
  classical
  by_cases grow : ShieldGrowth g f P
  · exact .inl grow
  let S:=shieldBlocks g f P
  let H:=g.quotientGraph.induce S
  letI:=Fintype.ofFinite S
  have hp : P≠[] := by rintro rfl; simp at long
  let w:=P.getLast hp
  let root : S := ⟨g.block w,P,w,.refl,List.getLast?_eq_getLast _,rfl⟩
  obtain ⟨i,_,v,cy⟩ := cycle_from_attained_block g simple f nd leg long safe grow root
  let emb : H ↪g g.quotientGraph := SimpleGraph.Embedding.induce S
  have lower := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _ (v.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have bound := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  have upper := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel,Nat.card_eq_fintype_card] at upper
  refine .inr ⟨⟨i,v,cy⟩,?_⟩
  change g.quotientGraph.girth≤Nat.card S
  rw [Nat.card_eq_fintype_card]
  exact (show g.quotientGraph.girth≤v.length from bound).trans upper

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_quotient_cycle
