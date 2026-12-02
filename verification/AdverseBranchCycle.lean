import AdverseStrictTail
import HoleTipBranches
import ResidentPorts
import BranchCycleCount

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
variable {α ι : Type} {e : α → α → Bool}

/-- Candidate cycle blocks in the vertices strictly after the four consecutive
ports. A regular block needs three distinct matching edges into that strict
tail. The simple quotient sends them to three distinct blocks. -/
def adverseRegion (g : Frame α ι e) (R : List α) (h w f b₄ : α) : Set ι :=
  {b | b≠g.block w ∧ (∀x,g.block x=b → x≠h → x∈R) ∧
    (b≠g.block f → b≠g.block (g.mate b₄) →
      ∃F : Fin 3 ↪ α, ∀j,g.block (F j)=b ∧ g.mate (F j)∈R)}

/-- Before the seam vertex is removed, every attainable block other than the
shield block has three distinct resident matching partners. -/
theorem adverse_attainable_ports [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      ∀b∈shieldBlocks g (H.f i) (D.f 4::R), b≠g.block (H.f i) →
      ∃F : Fin 3 ↪ α, ∀j,g.block (F j)=b ∧ g.mate (F j)∈D.f 4::R := by
  intro P nd law span safe
  by_cases done : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P
  · exact .inl done
  right
  let T := D.f 4::R
  let f := H.f i
  let L := K++[D.f 2,D.f 3]
  have seq : L++T=P := by simp [P,L,T,List.append_assoc]
  obtain ⟨stuck,whole,_,_⟩ := adverse_tail_core G g simple rep H D center far outer K R
    head last nz nd law span safe done
  have nt := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (seq.symm ▸ law)).2.1
  have ts : ¬Uses T f (g.mate f) := fun use=>safe (seq ▸ CubicTrap.PentagonFactor.prefix_uses L use)
  have nh : h∉T := fun v=>(span h).mp (seq ▸ List.mem_append_right L v) rfl
  intro b hit offF
  obtain ⟨away,full⟩ := whole _ hit
  have offRoot : b≠g.block (D.f 4) := fun eqv=>away (eqv.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  by_cases hb : b=g.block h
  · obtain ⟨U,u,run,tip,loc⟩ := hit
    have pm := reach_perm run.ordinary.reach
    have cleared : e u h≠true := fun sees =>
      stuck ⟨U,u,h,run,tip,nh,sees,same_block_unmarked g (loc.trans hb)⟩
    obtain ⟨F,ports⟩ := hole_tip_three_mates g (pm.nodup_iff.mpr nt)
      (reach_path g.symm lt run.ordinary.reach) (run.ordinary.head.trans rfl) tip
      (fun eqv=>offRoot (hb.trans eqv.symm)) (loc.trans hb) (fun hu=>nh (pm.mem_iff.mp hu))
      (fun x eqv ne=>pm.mem_iff.mpr (List.mem_cons_of_mem _ (full x (eqv.trans hb.symm) ne))) cleared
    exact ⟨F,fun j=>⟨(ports j).1.trans hb.symm,pm.mem_iff.mp (ports j).2⟩⟩
  · exact three_resident_ports g rfl nt lt ts stuck hit offRoot offF
      (fun eqv=>away (eqv.trans ((congrArg g.block outer).trans (CubicTrap.PentagonFactor.rim_blocks g D 2))))
      (fun x xb=>List.mem_cons_of_mem _ (full x xb (fun eqv=>hb (xb.symm.trans (congrArg g.block eqv)))))

/-- Every attainable tip block of a failing adverse tail passes the complete-block
and resident-port tests. -/
theorem adverse_attainable_region [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      shieldBlocks g (H.f i) (D.f 4::R) ⊆ E := by
  intro P E nd law span safe
  by_cases done : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P
  · exact .inl done
  right
  obtain ⟨_,whole,_,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe done
  have supply := (adverse_attainable_ports G g simple rep H D center far outer K R head last nz nd law span safe).resolve_left done
  intro b hit
  obtain ⟨away,full⟩ := whole _ hit
  refine ⟨away,full,?_⟩
  intro offF offSeam
  obtain ⟨F,ports⟩ := supply b hit offF
  refine ⟨F,fun k=>⟨(ports k).1,?_⟩⟩
  rcases List.mem_cons.mp (ports k).2 with seam|ok
  · have atSeam := (g.invol (F k)).symm.trans (congrArg g.mate seam)
    exact (offSeam ((ports k).1.symm.trans (congrArg g.block atSeam))).elim
  · exact ok

/-- Failure forces a quotient cycle whose vertices pass both the complete
block test and the three-resident-mates test on the original strict tail. -/
theorem adverse_branch_cycle [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      ∃j,∃c : (g.quotientGraph.induce E).Walk j j,c.IsCycle := by
  intro P E nd law span safe
  by_cases done : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P
  · exact .inl done
  right
  have inc := (adverse_attainable_region G g simple rep H D center far outer K R head last nz nd law span safe).resolve_left done
  obtain ⟨_,_,⟨j,c,cy⟩,_⟩ := adverse_tail_core G g simple rep H D center far outer K R
    head last nz nd law span safe done
  let emb := g.quotientGraph.induceHomOfLE inc
  exact ⟨_,c.map emb.toHom,cy.map emb.injective⟩


/-- The length bound concerns only the vertices strictly after port 4. -/
theorem adverse_tail_length [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨ 6*g.quotientGraph.girth≤R.length+3 := by
  intro P nd law span safe
  rcases adverse_branch_cycle G g simple rep H D center far outer K R head last nz nd law span safe
    with yes|⟨j,c,cy⟩
  · exact .inl yes
  right
  let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
  let emb : g.quotientGraph.induce E ↪g g.quotientGraph := SimpleGraph.Embedding.induce E
  let w := c.map emb.toHom
  have members b (hw : b∈w.support.tail) : b∈E := by
    have mem := List.mem_of_mem_tail hw
    change b∈(c.map emb.toHom).support at mem
    rw [SimpleGraph.Walk.support_map] at mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact u.property
  exact branch_cycle_count g simple w (cy.map emb.injective) h R (g.block (H.f i)) (g.block (g.mate (D.f 4)))
    (fun b hb=>(members b hb).2.1) (fun b hb=>(members b hb).2.2)

/-- If no regular block on the strict tail has three distinct quotient
neighbours represented there, the adverse path is repairable at any length. -/
theorem adverse_unbranched_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (noThree : ∀b, b≠g.block (H.f i) → b≠g.block (g.mate (D.f 4)) →
      ∀F : Fin 3 ↪ ι, ¬∀j, g.quotientGraph.Adj b (F j) ∧ ∃x∈R,g.block x=F j) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  intro P nd law span safe
  rcases adverse_branch_cycle G g simple rep H D center far outer K R head last nz nd law span safe
    with yes|⟨j,c,cy⟩
  · exact yes
  let E := adverseRegion g R h (D.f 0) (H.f i) (D.f 4)
  have ex (b : E) : b.val=g.block (H.f i) ∨ b.val=g.block (g.mate (D.f 4)) := by
    by_contra! no
    obtain ⟨F,occ⟩ := b.property.2.2 no.1 no.2
    let dest (j : Fin 3) := g.block (g.mate (F j))
    have inj : Function.Injective dest := fun a d eqv =>
      F.injective (simple _ _ ((occ a).1.trans (occ d).1.symm) eqv)
    exact noThree _ no.1 no.2 ⟨dest,inj⟩
      (fun k => ⟨⟨F k,(occ k).1,rfl⟩,_,(occ k).2,rfl⟩)
  letI := Fintype.ofFinite E
  let tag (b : E) := decide (b.val=g.block (H.f i))
  have inj : Function.Injective tag := by
    intro a b same
    by_cases ha : a.val=g.block (H.f i)
    · have hb : b.val=g.block (H.f i) := by simpa [tag,ha] using same.symm
      exact Subtype.ext (ha.trans hb.symm)
    · have hb : b.val≠g.block (H.f i) := by simpa [tag,ha] using same.symm
      exact Subtype.ext (((ex a).resolve_left ha).trans ((ex b).resolve_left hb).symm)
  have small := Fintype.card_le_of_injective tag inj
  have size := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at size
  change c.length≤Fintype.card E at size
  have low := cy.three_le_length
  simp only [Fintype.card_bool] at small
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_branch_cycle
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_length
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_unbranched_repairs
