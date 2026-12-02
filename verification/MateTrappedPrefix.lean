import MateNormalize
import PuncturedFull

namespace CubicTrap.PentagonFactor.MateForms
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.used_oriented from PentSaturation
open private CubicTrap.PentagonFactor.rim_surject CubicTrap.PentagonFactor.head_mem from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private PosaExchange.join_edges from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

/-- In the adverse orientation of the three-crossing state, the far side
of 1–0 is a terminal cycle. Failure forces a rooted prefix obstruction;
it contains only 1 and 2 from this pentagon. -/
theorem three_port_prefix (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (hole : g.mate (B.f 1)=h) (last : P.getLast?=some (B.f 4))
    (pat : Pattern g B P 11 true true) (fail : ¬TerminalRepair e P h) :
    ∃ A C : List α, P=A.reverse++C ∧ A.head?=some (B.f 1) ∧ C.head?=some (B.f 0) ∧
      C.getLast?=some (B.f 4) ∧ ¬CanGrowRight e A ∧
      (∀t,B.f t∈A ↔ t=1 ∨ t=2) ∧ (∀b∈g.tipBlocks A,b≠g.block (B.f 1)) := by
  have touch : e (B.f 1) h=true := hole ▸ (B.adj 1 _).mpr (.inr (.inr rfl))
  have adj : e (B.f 4) (B.f 0)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have edge₀ := (pat.1 0).mpr (by decide)
  have guard : Guard g B P :=
    ⟨fun u => (by decide : external true true 4≠true) ((pat.2 4).mp u),(pat.2 3).mpr (by decide)⟩
  rcases CubicTrap.PentagonFactor.used_oriented edge₀ with good|⟨l,t,sp⟩
  · obtain ⟨Q,s,ex⟩ := oriented_three_completion g B last guard good
    have run := s.run.rotations.reach
    exact (fail ⟨Q,Q,run,.refl _,⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm lg run,B.f 1,.inr ex,touch⟩).elim
  let A := (l++[B.f 1]).reverse
  let C := B.f 0::t
  have shape : P=A.reverse++C := by simpa [A,C,List.append_assoc] using sp
  have head : A.head?=some (B.f 1) := by simp [A]
  have ch : C.head?=some (B.f 0) := rfl
  have tl : C.getLast?=some (B.f 4) := by
    rw [shape,List.getLast?_append_of_ne_nil _ (by simp [C])] at last
    exact last
  have rev : P.reverse=C.reverse++A := by simp [shape,List.reverse_append]
  have stuck : ¬CanGrowRight e A := by
    intro grow
    apply fail
    apply TerminalRepair.flip g.symm
    rw [rev]
    have n := List.nodup_reverse.mpr nd
    have legal := List.chain'_reverse.mpr (lg.imp (fun _ _ x => g.symm _ _ x))
    rw [rev] at n legal
    exact terminal_cycle_repair g.symm C A ch tl head adj touch n legal
      (fun v hne => rev ▸ List.mem_reverse.mpr ((sup v).mpr hne)) grow
  have disj (x : α) (a : x∈A) (c : x∈C) : False :=
    (List.nodup_append.mp (shape ▸ nd)).2.2 (List.mem_reverse.mpr a) c
  have diff {i j : Fin 5} (ne : i≠j) := fun eqv : B.f i=B.f j => ne (B.f.injective eqv)
  have localize (i j : Fin 5) (ne : s(B.f i,B.f j)≠s(B.f 1,B.f 0)) (used : Uses P (B.f i) (B.f j)) :
      (B.f i∈A ∧ B.f j∈A) ∨ (B.f i∈C ∧ B.f j∈C) := by
    change s(B.f i,B.f j)∈edges P at used
    rw [shape,PosaExchange.join_edges (by simpa using head) ch,reverse_edges] at used
    rcases (Multiset.mem_add.mp used) with pair|c
    · have a := (Multiset.mem_add.mp pair).resolve_right (fun z => ne (Multiset.mem_singleton.mp z))
      exact .inl ⟨uses_mem a,uses_mem_right a⟩
    · exact .inr ⟨uses_mem c,uses_mem_right c⟩
  have neq {i j} (a : (i : Fin 5)≠0) (b : (j : Fin 5)≠0) : s(B.f i,B.f j)≠s(B.f 1,B.f 0) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with v|v
    · exact diff b v.2
    · exact diff a v.1
  have a₁ := CubicTrap.PentagonFactor.head_mem head
  have c₀ := CubicTrap.PentagonFactor.head_mem ch
  have c₄ := List.mem_of_getLast? tl
  have a₂ := ((localize 1 2 (neq (by decide) (by decide)) ((pat.1 1).mpr (by decide))).resolve_right
    (fun w => disj _ a₁ w.1)).2
  have c₃ := ((localize 3 4 (neq (by decide) (by decide)) ((pat.1 3).mpr (by decide))).resolve_left
    (fun w => disj _ w.2 c₄)).1
  have ports (i : Fin 5) : B.f i∈A ↔ i=1 ∨ i=2 := by
    fin_cases i <;> simp [a₁,a₂,show B.f 0∉A from fun m => disj _ m c₀,
      show B.f 3∉A from fun m => disj _ m c₃,show B.f 4∉A from fun m => disj _ m c₄]
  have apart (b) (access : b∈g.tipBlocks A) : b≠g.block (B.f 1) := by
    rintro rfl
    obtain ⟨Q,z,run,tail,row⟩ := access
    obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (row.trans (CubicTrap.PentagonFactor.rim_blocks g B 1))
    rcases (ports i).mp ((reach_perm run.reach).mem_iff.mp (List.mem_of_getLast? tail)) with rfl|rfl
    · exact stuck ⟨Q,B.f 1,B.f 0,run,tail,fun m => disj _ m c₀,(B.adj 1 _).mpr (.inl rfl)⟩
    · exact stuck ⟨Q,B.f 2,B.f 3,run,tail,fun m => disj _ m c₃,(B.adj 2 _).mpr (.inr (.inl rfl))⟩
  exact ⟨A,C,shape,head,ch,tl,stuck,ports,apart⟩

private theorem dense_two_roots [Finite ι] (g : Frame α ι e) (A : List α) (w u : α) (wm : w∈A) (um : u∈A)
    (wu : w≠u) (same : g.block u=g.block w)
    (apart : ∀ i∈g.tipBlocks A, i≠g.block w) (rich : ∀ i∈g.tipBlocks A, FourIn g A i)
    (one : ∃ b∈g.tipBlocks A, ∃ f : Fin 5 ↪ α, ∀ i,f i∈A ∧ g.block (f i)=b) :
    4 * Nat.card (g.tipBlocks A) + 3 ≤ A.length := by
  classical
  letI := Fintype.ofFinite (g.tipBlocks A)
  obtain ⟨b₀,mem₀,f,hf⟩ := one
  let b : g.tipBlocks A := ⟨b₀,mem₀⟩
  choose F hF using (show ∀ i : g.tipBlocks A, FourIn g A i from fun i => rich _ i.property)
  have extra : ∃ j : Fin 5, ∀ i : Fin 4, f j≠F b i := by
    by_contra! h
    choose L hL using h
    have inj : Function.Injective L := fun i j eqv => f.injective ((hL i).trans ((congrArg (F b) eqv).trans (hL j).symm))
    have le := Fintype.card_le_of_injective L inj
    simp at le
  obtain ⟨j,fresh⟩ := extra
  let send : (Fin 3 ⊕ (g.tipBlocks A × Fin 4)) → A.toFinset
    | .inl i => if i=0 then ⟨w,List.mem_toFinset.mpr wm⟩ else if i=1 then ⟨u,List.mem_toFinset.mpr um⟩ else ⟨f j,List.mem_toFinset.mpr (hf j).1⟩
    | .inr (c,i) => ⟨F c i,List.mem_toFinset.mpr (hF c i).1⟩
  have diff : w≠f j := fun eqv => apart b₀ mem₀ ((hf j).2.symm.trans (congrArg g.block eqv.symm))
  have uF : u≠f j := fun eqv => apart b₀ mem₀ (((hf j).2.symm.trans (congrArg g.block eqv.symm)).trans same)
  have uR (c : g.tipBlocks A) (i : Fin 4) : u≠F c i := fun eqv =>
    apart _ c.property (((hF c i).2.symm.trans (congrArg g.block eqv.symm)).trans same)
  have diffR (c : g.tipBlocks A) (i : Fin 4) : w≠F c i := fun eqv =>
    apart _ c.property ((hF c i).2.symm.trans (congrArg g.block eqv.symm))
  have diffF (c : g.tipBlocks A) (i : Fin 4) : f j≠F c i := by
    intro eqv
    have cb : c=b := Subtype.ext (((hF c i).2.symm.trans (congrArg g.block eqv.symm)).trans (hf j).2)
    subst c; exact fresh i eqv
  have inj : Function.Injective send := by
    rintro (i|⟨b₁,i⟩) (k|⟨c,k⟩) eqv
    · fin_cases i <;> fin_cases k <;> first | rfl | exact (diff (congrArg Subtype.val eqv)).elim | exact (diff (congrArg Subtype.val eqv.symm)).elim | exact (wu (congrArg Subtype.val eqv)).elim | exact (wu (congrArg Subtype.val eqv.symm)).elim | exact (uF (congrArg Subtype.val eqv)).elim | exact (uF (congrArg Subtype.val eqv.symm)).elim
    · fin_cases i <;> first | exact (diffR c k (congrArg Subtype.val eqv)).elim | exact (diffF c k (congrArg Subtype.val eqv)).elim | exact (uR c k (congrArg Subtype.val eqv)).elim
    · fin_cases k <;> first | exact (diffR b₁ i (congrArg Subtype.val eqv.symm)).elim | exact (diffF b₁ i (congrArg Subtype.val eqv.symm)).elim | exact (uR b₁ i (congrArg Subtype.val eqv.symm)).elim
    · have ee : F b₁ i=F c k := congrArg Subtype.val eqv
      have bc : b₁=c := Subtype.ext (((hF b₁ i).2.symm.trans (congrArg g.block ee)).trans (hF c k).2)
      obtain rfl := bc
      exact congrArg (fun t => Sum.inr (b₁,t)) ((F b₁).injective ee)
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at bound
  rw [Nat.card_eq_fintype_card,mul_comm]
  have upper := A.toFinset_card_le
  omega

/-- A three-crossing path ending at port 4 either admits a final two-edge
repair or its prescribed prefix, ending just before 0, already has at
least four times the quotient girth plus three vertices. -/
theorem three_port_repair_or_dense [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (hole : g.mate (B.f 1)=h) (last : P.getLast?=some (B.f 4))
    (pat : Pattern g B P 11 true true) :
    TerminalRepair e P h ∨ ∃ A C : List α, P=A.reverse++C ∧ A.head?=some (B.f 1) ∧
      C.head?=some (B.f 0) ∧ C.getLast?=some (B.f 4) ∧ ¬CanGrowRight e A ∧
      (∀t,B.f t∈A ↔ t=1 ∨ t=2) ∧ (∀b∈g.tipBlocks A,b≠g.block (B.f 1) ∧ FourIn g A b) ∧
      (∃ i, ∃ w : (g.quotientGraph.induce (g.tipBlocks A)).Walk i i,w.IsCycle) ∧
      4*Nat.card (g.tipBlocks A)+3≤A.length ∧ 4*g.quotientGraph.girth+3≤A.length := by
  classical
  by_cases ok : TerminalRepair e P h
  · exact .inl ok
  obtain ⟨A,C,shape,ah,ch,cl,stuck,ports,apart⟩ := three_port_prefix g B nd lg sup hole last pat ok
  have n := (shape ▸ nd)
  have aN := List.nodup_reverse.mp (List.nodup_append.mp n).1
  have aL := (List.chain'_reverse.mp (List.chain'_append.mp (shape ▸ lg)).1).imp
    (fun _ _ a => g.symm _ _ a)
  have rich := fun b hb => four_in_trapped_block g ah aN aL stuck hb (apart b hb)
  have full := rooted_full_block g ah aN aL stuck apart
  have same := (CubicTrap.PentagonFactor.rim_blocks g B 2).trans (CubicTrap.PentagonFactor.rim_blocks g B 1).symm
  have count := dense_two_roots g A (B.f 1) (B.f 2) ((ports 1).mpr (.inl rfl))
    ((ports 2).mpr (.inr rfl)) (fun q => (by decide : (1:Fin 5)≠2) (B.f.injective q))
    same apart rich full
  obtain ⟨cycles,lb⟩ := (extend_or_quotient_cycle g simple aN aL (by omega)).resolve_left stuck
  exact .inr ⟨A,C,shape,ah,ch,cl,stuck,ports,fun b hb => ⟨apart b hb,rich b hb⟩,cycles,count,
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 lb) 3).trans count⟩

end CubicTrap.PentagonFactor.MateForms
#print axioms CubicTrap.PentagonFactor.MateForms.three_port_prefix
#print axioms CubicTrap.PentagonFactor.MateForms.three_port_repair_or_dense
