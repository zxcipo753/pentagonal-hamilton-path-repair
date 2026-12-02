import SealedPentagonCycle
import AdverseBridge

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
variable {α ι : Type} {e : α → α → Bool}

/-- Every usable exterior contact of the suffix rooted at port 4
completes the adverse path, regardless of which side contains the inner
endpoint of the shield. In particular one may prepare the whole suffix. -/
theorem adverse_tail_contact [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H D : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2)
    (K R : List α) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    UsableGrowth g (H.f i) (D.f 4::R) → HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  intro P nd law span safe growth
  let f := H.f i
  let k := withoutEdge e f (g.mate f)
  let T := D.f 4::R
  let L := K++[D.f 2,D.f 3]
  have seq : L++T=P := by simp [P,L,T,List.append_assoc]
  obtain ⟨U,d,x,run,tip,out,ed,ok⟩ := growth
  have prep : Rooted k T U := run.deleted
  have guard : k d x=true := by
    simp only [k,withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
    exact fun eqv=>ok (Sym2.eq_swap.trans eqv)
  have right := (rooted_prefix L prep).reach
  have reach : Reach k P (L++U) := seq ▸ right
  have un : U≠[] := by rintro rfl; simp at tip
  have endtip : (L++U).getLast?=some d := (List.getLast?_append_of_ne_nil L un).trans tip
  by_cases hole : x=h
  · have phy := CubicTrap.PentagonFactor.Reach.change_relation reach (fun _ _=>withoutEdge_le _ _ _)
    exact LongTail.terminal_full G h rep nd span ⟨L++U,L++U,phy,.refl _,⟨edges (L++U),0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm law phy,d,.inr endtip,hole ▸ ed⟩
  have xin : x∈L := (List.mem_append.mp (seq.symm ▸ (span x).mpr hole)).resolve_right out
  have dis := (List.nodup_append.mp (seq.symm ▸ nd)).2.2
  have dm : d∈T := (reach_perm run.ordinary.reach).mem_iff.mp (List.mem_of_getLast? tip)
  have rim (a b : Fin 5) (ea : e (D.f a) (D.f b)=true) : k (D.f a) (D.f b)=true := by
    simp only [k,withoutEdge,ea,Bool.true_and,decide_eq_true_eq]
    exact same_block_unmarked g ((CubicTrap.PentagonFactor.rim_blocks g D b).trans
      (CubicTrap.PentagonFactor.rim_blocks g D a).symm)
  rcases List.mem_append.mp xin with old|two
  · have pre := rooted_prefix [D.f 2,D.f 3] prep
    exact ShieldEndpoint.prepared_return_repairs G g rep H center far nd law span safe
      (show Reach k P (K++([D.f 2,D.f 3]++T)) from .start) head last (by simpa using outer.symm)
      pre ((List.getLast?_append_of_ne_nil _ un).trans tip) (rim 0 1 ((D.adj ..).mpr (.inr (.inl rfl)))) ⟨x,old,guard⟩
  · change x∈[D.f 2,D.f 3] at two
    simp at two
    rcases two with rfl|rfl
    · rcases (D.adj 2 d).mp (g.symm _ _ ed) with one|three|mate
      · exact (dis (List.mem_append_left _ (one ▸ List.mem_of_getLast? last) : d∈L) dm).elim
      · exact (dis (show d∈L by simp [L,three]) dm).elim
      · have df : d=f := by rw [mate,←outer,g.invol]
        exact (ok (show s(d,D.f 2)=s(f,g.mate f) by rw [df,outer])).elim
    · have kh : K≠[] := by rintro rfl; simp at head
      exact ShieldEndpoint.prepared_closing_repairs G g rep nd law span
        (show Reach k P ((K++[D.f 2])++D.f 3::T) by simpa [P,T,List.append_assoc] using (Reach.start : Reach k P P))
        (by simpa [List.append_assoc,List.head?_append_of_ne_nil K kh] using head) (show T.head?=some (D.f 4) from rfl)
        prep tip guard ((D.adj ..).mpr (.inr (.inl rfl)))

/-- A failing adverse order has a quotient cycle made of pentagons that
lie wholly after port 4, with only the globally missing vertex excepted.
The count is on that strict tail alone. -/
theorem adverse_tail_core [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let B := shieldBlocks g (H.f i) (D.f 4::R)
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
      ¬UsableGrowth g (H.f i) (D.f 4::R) ∧
      (∀b∈B, b≠g.block (D.f 0) ∧ ∀x,g.block x=b → x≠h → x∈R) ∧
      (∃j,∃c : (g.quotientGraph.induce B).Walk j j,c.IsCycle) ∧ 5*g.quotientGraph.girth≤R.length+1 := by
  intro P B nd law span safe done
  let L := K++[D.f 2,D.f 3]
  let T := D.f 4::R
  have seq : L++T=P := by simp [L,T,P,List.append_assoc]
  have kh : K≠[] := by rintro rfl; simp at head
  have fullhead : P.head?=some (D.f 0) := (List.head?_append_of_ne_nil K kh).trans head
  have tailSafe : ¬Uses T (H.f i) (g.mate (H.f i)) :=
    fun used=>safe (seq ▸ CubicTrap.PentagonFactor.prefix_uses L used)
  have sep := (List.nodup_append.mp (show ((K++[D.f 2,D.f 3,D.f 4])++R).Nodup by
    simpa [P,List.append_assoc] using nd)).2.2
  have away x (m : x∈R) : g.block x≠g.block (D.f 4) := by
    intro eqv
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g D (eqv.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
    apply sep _ m
    fin_cases j
    · exact List.mem_append_left _ (by obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp head; simp [hl])
    · exact List.mem_append_left _ (List.mem_of_getLast? last)
    all_goals simp
  have no := fun gr => done (adverse_tail_contact G g rep H D center far outer K R head last nd law span safe gr)
  obtain ⟨whole,⟨j,c,cy⟩,count⟩ := all_ports_after_seam g simple (seq.symm ▸ nd) (seq.symm ▸ law)
    (fun v ne=>seq.symm ▸ (span v).mpr ne) (seq.symm ▸ fullhead)
    (CubicTrap.PentagonFactor.rim_blocks g D 4).symm away nz tailSafe no
  exact ⟨no,fun b hb=>⟨fun eqv=>(whole b hb).1 (eqv.trans (CubicTrap.PentagonFactor.rim_blocks g D 4).symm),(whole b hb).2⟩,⟨j,c,cy⟩,count⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_contact
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_tail_core
