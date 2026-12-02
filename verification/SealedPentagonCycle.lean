import FourPortShieldArrival
import LongTailPruning

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- Four occupied ports leave room for at most one missing vertex in a block. -/
private theorem same_absence (g : Frame α ι e) {S : List α} {b : ι} (four : FourIn g S b)
    {w v : α} (wb : g.block w=b) (vb : g.block v=b) (aw : w∉S) (av : v∉S) : v=w := by
  classical
  by_contra distinct
  obtain ⟨F,occ⟩ := four
  let both : Fin 4 ⊕ Bool → α := Sum.elim F (fun t => if t then w else v)
  have row (j) : g.block (both j)=b := by
    cases j with
    | inl i => exact (occ i).2
    | inr t => cases t <;> simp [both,wb,vb]
  have inj : Function.Injective both := by
    rintro (i|t) (j|s) eqv
    · exact congrArg Sum.inl (F.injective eqv)
    · cases s <;> simp [both] at eqv
      · exact (av (eqv ▸ (occ i).1)).elim
      · exact (aw (eqv ▸ (occ i).1)).elim
    · cases t <;> simp [both] at eqv
      · exact (av (eqv.symm ▸ (occ j).1)).elim
      · exact (aw (eqv.symm ▸ (occ j).1)).elim
    · cases t <;> cases s <;> simp_all [both]
  have coordInj : Function.Injective (fun j => (g.coord (both j)).2) :=
    fun i j eqv => inj (g.coord.injective (Prod.ext ((row i).trans (row j).symm) eqv))
  have bound := Fintype.card_le_of_injective _ coordInj
  simp at bound

/-- If a protected suffix cannot grow, has a single port of its root block,
and the opposite tip is in that same block, every attainable tip block
is wholly contained in the strict suffix, up to the global hole. -/
theorem all_ports_after_seam [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {K R : List α} {r w h f : α}
    (nd : (K++r::R).Nodup) (law : EdgeChain e (K++r::R))
    (span : ∀v,v≠h → v∈K++r::R) (head : (K++r::R).head?=some w)
    (same : g.block w=g.block r) (away : ∀x∈R,g.block x≠g.block r)
    (nz : R≠[]) (safe : ¬Uses (r::R) f (g.mate f))
    (blocked : ¬UsableGrowth g f (r::R)) :
    (∀b∈shieldBlocks g f (r::R), b≠g.block r ∧ ∀x,g.block x=b → x≠h → x∈R) ∧
    (∃i, ∃c : (g.quotientGraph.induce (shieldBlocks g f (r::R))).Walk i i,c.IsCycle) ∧
    5*g.quotientGraph.girth≤R.length+1 := by
  classical
  let T := shieldBlocks g f (r::R)
  have len : 2≤(r::R).length := by cases R <;> simp_all
  have nr := (List.nodup_append.mp nd).2.1
  have lr := (List.chain'_append.mp law).2.1
  have whole (b : ι) (hit : b∈T) : b≠g.block r ∧ ∀x,g.block x=b → x≠h → x∈R := by
    have diff : b≠g.block r := by
      obtain ⟨Q,u,run,tip,loc⟩ := hit
      have pm := reach_perm run.ordinary.reach
      have split := List.mem_cons.mp (pm.mem_iff.mp (List.mem_of_getLast? tip))
      rcases split with rfl|inR
      · exact ((CubicTrap.PentagonFactor.ends_separate (pm.nodup_iff.mpr nr)
          (pm.length_eq ▸ len) (run.ordinary.head.trans rfl) tip) rfl).elim
      · exact fun eqv => away _ inR (loc.trans eqv)
    refine ⟨diff,?_⟩
    have four := usable_four_in_trapped_block g (show (r::R).head?=some r from rfl) nr lr blocked hit diff
    intro x xb live
    by_contra out
    have ax : x∉r::R := by
      simp only [List.mem_cons,not_or]
      exact ⟨fun eqv=>diff (xb.symm.trans (congrArg g.block eqv)),out⟩
    have single v (vb : g.block v=g.block x) (av : v∉r::R) :=
      same_absence g four xb (vb.trans xb) ax av
    have first := (missing_is_hole_or_tip g nd law span rfl (fun eqv => diff (xb.symm.trans eqv.symm)) ax single).resolve_left live
    have wx := Option.some.inj (head.symm.trans first)
    exact diff ((xb.symm.trans (congrArg g.block wx.symm)).trans same)
  obtain ⟨i,c,cy⟩ := (usable_or_quotient_cycle g simple f nr lr len safe).resolve_left blocked
  refine ⟨whole,⟨i,c,cy⟩,?_⟩
  letI := Fintype.ofFinite T
  let emb : g.quotientGraph.induce T ↪g g.quotientGraph := SimpleGraph.Embedding.induce T
  have lo := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _ (c.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lo
  have girth := ENat.toNat_le_toNat lo (ENat.coe_ne_top _)
  change g.quotientGraph.girth≤c.length at girth
  have size := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at size
  change c.length≤Fintype.card T at size
  let send (v : T × Fin 5) : (h::R).toFinset := by
    let x := g.coord.symm (v.1.val,v.2)
    have xb : g.block x=v.1.val := congrArg Prod.fst (g.coord.apply_symm_apply _)
    refine ⟨x,List.mem_toFinset.mpr (List.mem_cons.mpr ?_)⟩
    exact or_iff_not_imp_left.mpr ((whole _ v.1.property).2 _ xb)
  have inj : Function.Injective send := by
    rintro ⟨b,j⟩ ⟨a,k⟩ eqv
    have pair := g.coord.symm.injective (congrArg Subtype.val eqv)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (congrArg (fun p : ι × Fin 5 => p.2) pair)
  have count := Fintype.card_le_of_injective send inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at count
  have bound := (h::R).toFinset_card_le
  simp only [List.length_cons] at bound
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.all_ports_after_seam
