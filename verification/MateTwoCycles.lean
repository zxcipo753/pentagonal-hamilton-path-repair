import HoleNeighborSweep
import MateTrappedPrefix

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.MateForms.dense_two_roots from MateTrappedPrefix
open private CubicTrap.PentagonFactor.rim_surject CubicTrap.PentagonFactor.head_mem from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem separate_four_sets (g : Frame α ι e) {W S : List α} {b : ι}
    (cut : ∀{w}, w∈W → w∈S → False) (first : FourIn g W b) (second : FourIn g S b) : False := by
  obtain ⟨f,hf⟩ := first
  obtain ⟨k,hk⟩ := second
  let pick : Fin 4 ⊕ Fin 4 → α := Sum.elim f k
  have member (i) : g.block (pick i)=b := by cases i with
    | inl j => exact (hf j).2
    | inr j => exact (hk j).2
  have inj : Function.Injective pick := by
    rintro (i|i) (j|j) eqv
    · exact congrArg Sum.inl (f.injective eqv)
    · change f i=k j at eqv
      exact (cut (hf i).1 (eqv ▸ (hk j).1)).elim
    · change k i=f j at eqv
      exact (cut (hf j).1 (eqv.symm ▸ (hk i).1)).elim
    · exact congrArg Sum.inr (k.injective eqv)
  have injpos : Function.Injective (fun i => (g.coord (pick i)).2) :=
    fun i j ij => inj (g.coord.injective (Prod.ext ((member i).trans (member j).symm) ij))
  have bd := Fintype.card_le_of_injective _ injpos
  simp at bd

/-- If a trapped arm of the one-vertex sweep returns a moving tip to its
root block, either the opposite end repairs or the two rooted arms have
disjoint cyclic quotient supports and the order has the stated girth bound. -/
theorem mate_two_cycles [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (W S : List α) {h : α}
    (w1 : W.getLast?=some (B.f 1)) (w0 : B.f 0∈W) (s2 : S.head?=some (B.f 2))
    (hole : g.mate (B.f 1)=h) (sz : 2≤S.length) (nd : (W++S).Nodup)
    (legal : (W++S).Chain' (fun x y => e x y=true)) (sup : ∀z, z∈W++S ↔ z≠h)
    (stuck : ¬CanGrowRight e S) (vis : g.block (B.f 2)∈g.tipBlocks S) :
    TerminalRepair e (W++S) h ∨
      (B.f 4∈S ∧ ¬CanGrowRight e W.reverse ∧ Disjoint (g.tipBlocks W.reverse) (g.tipBlocks S) ∧
       (∃i, ∃t : (g.quotientGraph.induce (g.tipBlocks W.reverse)).Walk i i, t.IsCycle) ∧
       (∃i, ∃t : (g.quotientGraph.induce (g.tipBlocks S)).Walk i i, t.IsCycle) ∧
       4*g.quotientGraph.girth+3≤W.length ∧ 8*g.quotientGraph.girth+2≤(W++S).length) := by
  classical
  by_cases ok : TerminalRepair e (W++S) h
  · exact .inl ok
  right
  have nw := (List.nodup_append.mp nd).1
  have ns := (List.nodup_append.mp nd).2.1
  have cut := (List.nodup_append.mp nd).2.2
  have lw := (List.chain'_append.mp legal).1
  have ls := (List.chain'_append.mp legal).2.1
  have m1 := List.mem_of_getLast? w1
  have m2 := CubicTrap.PentagonFactor.head_mem s2
  have touch : e (B.f 1) h=true := hole ▸ (B.adj 1 _).mpr (.inr (.inr rfl))
  obtain ⟨T,z,run,last,loc⟩ := vis
  have pm := reach_perm run.reach
  obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B
    (loc.trans (CubicTrap.PentagonFactor.rim_blocks g B 2))
  have mi := pm.mem_iff.mp (List.mem_of_getLast? last)
  have iz : i=3 := by
    fin_cases i
    · exact (cut w0 mi).elim
    · exact (cut m1 mi).elim
    · exact (CubicTrap.PentagonFactor.ends_separate (pm.nodup_iff.mpr ns)
        (by rw [pm.length_eq]; exact sz) (run.head.trans s2) last rfl).elim
    · rfl
    · exact (stuck ⟨T,B.f 4,B.f 0,run,last,fun hi => cut w0 hi,(B.adj ..).mpr (.inr (.inl rfl))⟩).elim
  subst i
  have m4 : B.f 4∈S := by
    by_contra n
    exact stuck ⟨T,B.f 3,B.f 4,run,last,n,(B.adj ..).mpr (.inr (.inl rfl))⟩
  have wh : W.reverse.head?=some (B.f 1) := by simpa using w1
  have wstuck : ¬CanGrowRight e W.reverse := by
    intro grown
    have pre := (rooted_prefix W run).reach
    have pt := reach_perm pre
    have n := List.nodup_reverse.mpr (pt.nodup_iff.mpr nd)
    have leg := List.chain'_reverse.mpr ((reach_path g.symm legal pre).imp (fun _ _ xy => g.symm _ _ xy))
    rw [List.reverse_append] at n leg
    have term := terminal_cycle_repair g.symm T W.reverse (run.head.trans s2) last wh
      ((B.adj 3 _).mpr (.inl rfl)) touch n leg (by
        intro z nh
        rw [← List.reverse_append]
        exact List.mem_reverse.mpr (pt.mem_iff.mpr ((sup z).mpr nh))) grown
    have link : UpToReverse e (W++S) (W++T) := .inl pre
    exact ok (link.term g.symm (TerminalRepair.flip g.symm (by simpa only [List.reverse_append] using term)))
  have wn := List.nodup_reverse.mpr nw
  have wl := List.chain'_reverse.mpr (lw.imp (fun _ _ a => g.symm _ _ a))
  have wreach (b) (mem : b∈g.tipBlocks W.reverse) : b≠g.block (B.f 1) := by
    rintro rfl
    obtain ⟨Q,z,rt,tip,bl⟩ := mem
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B
      (bl.trans (CubicTrap.PentagonFactor.rim_blocks g B 1))
    have memw := List.mem_reverse.mp ((reach_perm rt.reach).mem_iff.mp (List.mem_of_getLast? tip))
    fin_cases j
    · exact wstuck ⟨Q,B.f 0,B.f 4,rt,tip,fun m => cut (List.mem_reverse.mp m) m4,(B.adj ..).mpr (.inl rfl)⟩
    · exact wstuck ⟨Q,B.f 1,h,rt,tip,fun m => (sup h).mp (List.mem_append_left _ (List.mem_reverse.mp m)) rfl,touch⟩
    · exact cut memw m2
    · exact cut memw mi
    · exact cut memw m4
  have rich (b) (mem : b∈g.tipBlocks W.reverse) := four_in_trapped_block g wh wn wl wstuck mem (wreach b mem)
  have full := rooted_full_block g wh wn wl wstuck wreach
  have block (i j : Fin 5) := (CubicTrap.PentagonFactor.rim_blocks g B i).trans (CubicTrap.PentagonFactor.rim_blocks g B j).symm
  have different : B.f 1≠B.f 0 := fun eqv => (by decide : (1:Fin 5)≠0) (B.f.injective eqv)
  have den := CubicTrap.PentagonFactor.MateForms.dense_two_roots g W.reverse (B.f 1) (B.f 0)
    (List.mem_reverse.mpr m1) (List.mem_reverse.mpr w0) different (block 0 1) wreach rich full
  have dis : Disjoint (g.tipBlocks W.reverse) (g.tipBlocks S) := by
    apply Set.disjoint_left.mpr
    intro b bw bs
    have nonroot : b≠g.block (B.f 2) := fun eqv => wreach b bw (eqv.trans (block 2 1))
    exact separate_four_sets g (fun a bs => cut (List.mem_reverse.mp a) bs)
      (rich b bw) (four_in_trapped_block g s2 ns ls stuck bs nonroot)
  have ⟨wc,wg⟩ := (extend_or_quotient_cycle g simple wn wl (by omega)).resolve_left wstuck
  have ⟨sc,sg⟩ := rooted_girth_obstruction g simple s2 ns ls sz stuck
  simp only [List.length_reverse] at den
  rw [List.length_append]
  exact ⟨m4,wstuck,dis,wc,sc,by omega,by omega⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.mate_two_cycles
