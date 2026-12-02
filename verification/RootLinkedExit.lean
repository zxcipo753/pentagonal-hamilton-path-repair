import OpenPentagon
import RootTargetShield

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.SaturatedRouting.dichotomy from OpenPentagon
open private CubicTrap.PentagonFactor.SaturatedRouting.rim_adj from SaturatedRouting
open private CubicTrap.PentagonFactor.StrandRoutes.tail_pivot from StrandRoutes
open private CubicTrap.PentagonFactor.last_exc from PentFourExit
variable {α ι : Type} {e : α → α → Bool}

/-- In either nonexceptional pairing the whole terminal piece, starting at
the root-linked port, closes after at most one neutral turn. The prefix W is
literally the original vertex list in the resulting ordering. -/
theorem nonexceptional_closure (g : Frame α ι e) (B : Rim e g.mate) (W X Y : List α)
    {k a b c z : Port} (uniq : [k,a,b,c,z].Nodup) (ok : legal k (a,b) (c,z)=true)
    (nonexc : pairedNeighbours k (a,b) (c,z)=false) :
    let D := excursion g.mate (B.f a) X (B.f b) ++ excursion g.mate (B.f c) Y (B.f z)
    let P := W++B.f k::D
    EdgeChain e P → ∃ C v, C.head?=some (B.f k) ∧ C.getLast?=some v ∧ e v (B.f k)=true ∧
      (P=W++C ∨ W++C ∈ rightMoves e P) ∧ matchingEdges g.mate P=matchingEdges g.mate (W++C) := by
  intro D P lg
  have table := CubicTrap.PentagonFactor.SaturatedRouting.dichotomy k a b c z uniq ok
  rcases table with ex|close|⟨change,close⟩
  · simp [nonexc] at ex
  · refine ⟨B.f k::D,B.f z,rfl,?_,CubicTrap.PentagonFactor.SaturatedRouting.rim_adj B close,.inl rfl,rfl⟩
    have dz : D.getLast?=some (B.f z) :=
      (List.getLast?_append_of_ne_nil _ (by simp [excursion])).trans (CubicTrap.PentagonFactor.last_exc ..)
    simp [List.getLast?_cons,dz]
  · let s : StrandRoutes.Order := ⟨k,a,b,c,z⟩
    let C := B.f k::(excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f z) Y.reverse (B.f c))
    have can : StrandRoutes.near s.z s.b=true := by simpa [StrandRoutes.near,s,rim,or_comm] using change
    have pv := CubicTrap.PentagonFactor.StrandRoutes.tail_pivot B (s:=s) (W++[B.f k]) X Y can
    have old : s.path B (W++[B.f k]) X Y=P := by simp [P,D,StrandRoutes.Order.path,s,List.append_assoc]
    have new : s.tailTurn.path B (W++[B.f k]) X Y.reverse=W++C := by
      simp [C,StrandRoutes.Order.path,StrandRoutes.Order.tailTurn,s,List.append_assoc]
    have mv := pv.move
    rw [old,new] at mv
    have same := matchCount_neutral g.mate g.invol pv.balance (B.external b z) (B.external b c)
    rw [old,new] at same
    have lv : C.getLast?=some (B.f c) := by
      have lt := pv.last
      rw [new,List.getLast?_append_of_ne_nil _ (show C≠[] by simp [C])] at lt
      exact lt
    exact ⟨C,B.f c,rfl,lv,CubicTrap.PentagonFactor.SaturatedRouting.rim_adj B close,.inr mv,(neutral_right g lg mv same.symm).1⟩

/-- The attachment target in both nonexceptional pairing types. One may use
any contact after shielded prefix growth, or the short-separated-prefix bound.
The pre-exchange rotations keep the far matching edge absent throughout. -/
theorem root_linked_target [DecidableEq α] [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (A X Y : List α) {k a b c z : Port} {h f : α}
    (uniq : [k,a,b,c,z].Nodup) (ok : legal k (a,b) (c,z)=true)
    (nonexc : pairedNeighbours k (a,b) (c,z)=false) (ak : A.getLast?=some (B.f k))
    (touch : e (g.mate (B.f k)) h=true) :
    let D := excursion g.mate (B.f a) X (B.f b) ++ excursion g.mate (B.f c) Y (B.f z)
    let P := A++D
    P.Nodup → EdgeChain e P → (∀v,v≠h → v∈P) → Uses P (B.f k) (g.mate (B.f k)) →
    ¬Uses P f (g.mate f) →
    ∃W, A=W++[B.f k] ∧ W.getLast?=some (g.mate (B.f k)) ∧
      ((∃Q t x, Rooted (withoutEdge e f (g.mate f)) W.reverse Q ∧ Q.getLast?=some t ∧ x∉W ∧ e t x=true) ∨
         ((f∉W ∨ g.mate f∉W) ∧ W.length+1<4*g.quotientGraph.girth) →
       ∃U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T f (g.mate f)) P U ∧
         U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ∃v,IsEnd V v ∧ e v h=true) := by
  classical
  intro D P nd lg spans uk safe
  obtain ⟨W,cut,wx⟩ := root_strand_attachment g B A X Y k a b c z ak nd uk
  have shape : P=W++B.f k::D := by simp [P,cut]
  refine ⟨W,cut,wx,?_⟩
  obtain ⟨C,v,ch,cv,close,how,eqv⟩ := nonexceptional_closure g B W X Y uniq ok nonexc (shape ▸ lg)
  rw [←shape] at how eqv
  have safeQ : ¬Uses (W++C) f (g.mate f) := by
    intro used
    have mem : s(f,g.mate f)∈matchingEdges g.mate (W++C) := Multiset.mem_filter.mpr
      ⟨used,(marked_pair _ g.invol ..).mpr rfl⟩
    rw [←eqv] at mem
    exact safe (Multiset.mem_filter.mp mem).1
  have pre : HaarPentagon.GuardedTurns e (fun T => ¬Uses T f (g.mate f)) P (W++C) := by
    rcases how with eqn|mv
    · exact eqn ▸ .refl
    · exact Relation.ReflTransGen.single ⟨.inl mv,safeQ⟩
  have reach := pre.reach
  have nn := (reach_perm reach).nodup_iff.mpr nd
  have leg := reach_path g.symm lg reach
  have sup {x} (off : x≠h) := (reach_perm reach).mem_iff.mpr (spans x off)
  intro either
  have repaired : ∃U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T f (g.mate f)) (W++C) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ∃v,IsEnd V v ∧ e v h=true := by
    rcases either with grow|⟨sep,low⟩
    · exact mixed_root_strand_target f (g.mate f) W C _ _ _ h g.symm wx ch cv close touch nn leg safeQ
        (fun _ off => sup off) grow
    · exact short_separated_root_target g simple f (g.mate f) W C _ _ _ h wx ch cv close touch nn leg safeQ
        (fun _ off => sup off) sep low
  obtain ⟨U,V,rt,rest⟩ := repaired
  exact ⟨U,V,pre.trans rt,rest⟩

/-- Without a shield, failure forces the same peeled prefix to be
trapped, to meet the rooted girth bound and to contain a quotient
cycle amongst its reachable endpoint blocks. -/
theorem root_linked_obstruction [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (A X Y : List α) {k a b c z : Port} {h : α}
    (uniq : [k,a,b,c,z].Nodup) (ok : legal k (a,b) (c,z)=true)
    (nonexc : pairedNeighbours k (a,b) (c,z)=false) (ak : A.getLast?=some (B.f k))
    (touch : e (g.mate (B.f k)) h=true) :
    let D := excursion g.mate (B.f a) X (B.f b) ++ excursion g.mate (B.f c) Y (B.f z)
    let P := A++D
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → Uses P (B.f k) (g.mate (B.f k)) →
    ∃W, A=W++[B.f k] ∧ W.getLast?=some (g.mate (B.f k)) ∧
       (TerminalRepair e P h ∨ (¬CanGrowRight e W.reverse ∧ 4*g.quotientGraph.girth≤W.length+1 ∧
        ∃i,∃q : (g.quotientGraph.induce (g.tipBlocks W.reverse)).Walk i i,q.IsCycle)) := by
  classical
  intro D P nd lg sup uk
  have off : h∉P := fun u => (sup h).mp u rfl
  have safe : ¬Uses P h (g.mate h) := fun u => off (uses_mem u)
  obtain ⟨W,cut,wx,crit⟩ := root_linked_target g simple B A X Y uniq ok nonexc ak touch
      nd lg (fun v ne => (sup v).mpr ne) uk safe
  refine ⟨W,cut,wx,?_⟩
  by_cases done : TerminalRepair e P h
  · exact .inl done
  right
  have shape : P=W++B.f k::D := by simp [P,cut]
  have outside : h∉W := fun inside => off (shape ▸ List.mem_append_left _ inside)
  have fail : ¬CanGrowRight e W.reverse := by
    rintro ⟨Q,t,x,run,last,fresh,adj⟩
    have shield := run.change_relation (k:=withoutEdge e h (g.mate h)) (by
      intro u hu v hv edge
      simp only [List.mem_reverse] at hu hv
      simp only [withoutEdge,edge,Bool.true_and,decide_eq_true_eq]
      intro same
      rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact outside (by assumption))
    obtain ⟨U,V,pre,pm,cost,leg,tip⟩ := crit (.inl ⟨Q,t,x,shield,last,by simpa using fresh,adj⟩)
    exact done ⟨U,V,pre.reach,pm,cost,leg,tip⟩
  have len : 2≤W.length := by
    cases W with
    | nil => contradiction
    | cons a q => cases q with
      | cons => simp
      | nil =>
        have eqv : a=g.mate (B.f k) := by simpa using wx
        have hd : P.head?=some (g.mate (B.f k)) := by simp [shape,eqv]
        exact (done (.exposed lg (.inl hd) touch)).elim
  have wl := (List.chain'_append.mp (shape ▸ lg)).1
  obtain ⟨cyc,bound⟩ := rooted_girth_obstruction g simple (by simpa using wx : W.reverse.head?=_)
    (List.nodup_reverse.mpr (List.nodup_append.mp (shape ▸ nd)).1)
    (List.chain'_reverse.mpr (wl.imp (fun u v uv => g.symm u v uv))) (by simpa using len) fail
  exact ⟨fail,by simpa using bound,cyc⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.nonexceptional_closure
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.root_linked_target
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.root_linked_obstruction
