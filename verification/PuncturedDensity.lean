import PuncturedRim

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private forced_two impossible_end from PentSaturation
open private rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- Four distinct vertices in the block all belong to the indicated support. -/
def FourIn (g : Frame α ι e) (p : List α) (b : ι) : Prop :=
  ∃ f : Fin 4 ↪ α, ∀ i, f i∈p ∧ g.block (f i)=b

private theorem head_mem {p : List α} {x : α} (h : p.head?=some x) : x∈p := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

private theorem rim_surject (g : Frame α ι e) (B : Rim e g.mate) {z : α}
    (same : g.block z=g.block (B.f 0)) : ∃ i,B.f i=z := by
  let pos (i : Fin 5) := (g.coord (B.f i)).2
  have inject : Function.Injective pos := by
    intro i j eqv
    exact B.f.injective (g.coord.injective (Prod.ext ((rim_blocks g B i).trans (rim_blocks g B j).symm) eqv))
  obtain ⟨i,t⟩ := Finite.surjective_of_injective inject (g.coord z).2
  exact ⟨i,g.coord.injective (Prod.ext ((rim_blocks g B i).trans same.symm) t)⟩

/-- Three consecutive vertices surrounding a trapped moving end cannot
be all of its block support, away from the fixed end. Otherwise both rim
neighbours would be forced to use their edge to the same terminal vertex. -/
theorem four_in_trapped_block (g : Frame α ι e) {A : List α} {r : α} (head : A.head?=some r)
    (nd : A.Nodup) (legal : A.Chain' (fun x y => e x y=true)) (bad : ¬CanGrowRight e A)
    {b : ι} (access : b∈g.tipBlocks A) (nonroot : b≠g.block r) : FourIn g A b := by
  classical
  obtain ⟨q,z,run,last,eqv⟩ := access
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=b := (rim_blocks g B i).trans ((congrArg g.block zero).trans eqv)
  have perm := reach_perm run.reach
  have nq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm legal run.reach
  have at₀ : q.getLast?=some (B.f 0) := zero ▸ last
  have nb (i : Fin 5) (adj : e (B.f 0) (B.f i)=true) : B.f i∈A := by
    by_contra no
    exact bad ⟨q,z,B.f i,run,last,no,zero ▸ adj⟩
  have m₀ := perm.mem_iff.mp (List.mem_of_getLast? at₀)
  have m₁ := nb 1 ((B.adj ..).mpr (.inr (.inl rfl)))
  have m₄ := nb 4 ((B.adj ..).mpr (.inl rfl))
  have int (i : Fin 5) (ne : i≠0) : ¬IsEnd q (B.f i) := by
    rintro (atR|atZ)
    · have eqr := Option.some.inj (atR.symm.trans (run.head.trans head))
      exact nonroot ((row i).symm.trans (congrArg g.block eqr))
    · exact ne (B.f.injective (Option.some.inj (atZ.symm.trans at₀)))
  have either : B.f 2∈A ∨ B.f 3∈A := by
    by_contra! no
    have one := (forced_two (a:=B.f 0) (b:=g.mate (B.f 1)) nq (perm.mem_iff.mpr m₁) (int 1 (by decide)) (by
      intro u used
      rcases (B.adj 1 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact .inl h
      · exact (no.1 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inr h)).1
    have four := (forced_two (a:=B.f 0) (b:=g.mate (B.f 4)) nq (perm.mem_iff.mpr m₄) (int 4 (by decide)) (by
      intro u used
      rcases (B.adj 4 _).mp (uses_legal g.symm lq used) with h|h|h
      · exact (no.2 (h ▸ perm.mem_iff.mp (uses_mem (uses_symm used)))).elim
      · exact .inl h
      · exact .inr h)).1
    exact impossible_end nq (fun t => (by decide : (1:Fin 5)≠4) (B.f.injective t))
      (uses_symm one) (uses_symm four) (.inr at₀)
  rcases either with m₂|m₃
  · let f : Fin 4 → Fin 5 := ![0,1,2,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₂ | exact m₄
  · let f : Fin 4 → Fin 5 := ![0,1,3,4]
    have inj : Function.Injective f := by decide
    refine ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
    fin_cases i <;> first | exact m₀ | exact m₁ | exact m₃ | exact m₄

private theorem dense_size [Finite ι] (g : Frame α ι e) (A : List α) (w : α) (wm : w∈A)
    (apart : ∀ i∈g.tipBlocks A, i≠g.block w) (rich : ∀ i∈g.tipBlocks A, FourIn g A i) :
    4 * Nat.card (g.tipBlocks A) + 1 ≤ A.length := by
  classical
  letI := Fintype.ofFinite (g.tipBlocks A)
  choose F hF using (show ∀ b : g.tipBlocks A, FourIn g A b from fun b => rich _ b.property)
  let send : Option (g.tipBlocks A × Fin 4) → A.toFinset
    | none => ⟨w,List.mem_toFinset.mpr wm⟩
    | some (b,i) => ⟨F b i,List.mem_toFinset.mpr (hF b i).1⟩
  have inj : Function.Injective send := by
    rintro (_|⟨b,i⟩) (_|⟨c,j⟩) eqv
    · rfl
    · have e₁ : w=F c j := congrArg Subtype.val eqv
      exact (apart _ c.property ((hF c j).2.symm.trans (congrArg g.block e₁.symm))).elim
    · have e₁ : F b i=w := congrArg Subtype.val eqv
      exact (apart _ b.property ((hF b i).2.symm.trans (congrArg g.block e₁))).elim
    · have e₁ : F b i=F c j := congrArg Subtype.val eqv
      have bc : b=c := Subtype.ext (((hF b i).2.symm.trans (congrArg g.block e₁)).trans (hF c j).2)
      obtain rfl := bc
      exact congrArg (fun k => some (b,k)) ((F b).injective e₁)
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at bound
  rw [Nat.card_eq_fintype_card,mul_comm]
  exact bound.trans A.toFinset_card_le

/-- Necessary obstruction for any path reaching the hole's pentagon
without admitting a final two-edge repair. There is a disjoint prefix and
terminal cycle. The reachable blocks of the trapped prefix contain a
quotient cycle; each contains at least four prefix vertices, and the fixed
end's block lies outside. In particular the prefix has >=4*girth+1 vertices. -/
theorem punctured_dense_cycle [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {p : List α} (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (support : ∀ v,v∈p ↔ v≠B.f 0) (last : p.getLast?=some (B.f 2))
    (fail : ¬TerminalRepair e p (B.f 0)) :
    ∃ A C : List α, p=A.reverse++C ∧ A.head?=some (B.f 4) ∧
      C.head?=some (B.f 3) ∧ C.getLast?=some (B.f 2) ∧ ¬CanGrowRight e A ∧
      (∀ b∈g.tipBlocks A, b≠g.block (B.f 4) ∧ FourIn g A b) ∧
      (∃ i, ∃ w : (g.quotientGraph.induce (g.tipBlocks A)).Walk i i, w.IsCycle) ∧
      4*g.quotientGraph.girth+1 ≤ A.length := by
  obtain ⟨A,C,shape,head,hc,lc,sz,stuck⟩ := punctured_prefix_trap g B nd legal support last fail
  have n := (shape ▸ nd)
  have aN := List.nodup_reverse.mp (List.nodup_append.mp n).1
  have lrev := (List.chain'_append.mp (shape ▸ legal)).1
  have aL := (List.chain'_reverse.mp lrev).imp (fun _ _ adj => g.symm _ _ adj)
  have apart (b) (reach : b∈g.tipBlocks A) : b≠g.block (B.f 4) := by
    obtain ⟨q,z,run,tip,hz⟩ := reach
    intro eqb
    obtain ⟨i,eqi⟩ := rim_surject g B ((hz.trans eqb).trans (rim_blocks g B 4))
    have xA : B.f i∈A := eqi.symm ▸ (reach_perm run.reach).mem_iff.mp (List.mem_of_getLast? tip)
    have nc : B.f i∉C := fun inc => (List.nodup_append.mp n).2.2 (List.mem_reverse.mpr xA) inc
    have hz₀ : B.f 0∉A := fun mem => (support _).mp (shape.symm ▸ List.mem_append_left _ (List.mem_reverse.mpr mem)) rfl
    have adjacent (ed : e (B.f i) (B.f 0)=true) := stuck ⟨q,z,_,run,tip,hz₀,eqi ▸ ed⟩
    fin_cases i
    · exact hz₀ xA
    · exact adjacent ((B.adj ..).mpr (.inl rfl))
    · exact nc (List.mem_of_getLast? lc)
    · exact nc (head_mem hc)
    · exact adjacent ((B.adj ..).mpr (.inr (.inl rfl)))
  have thick (b) (reach : b∈g.tipBlocks A) := four_in_trapped_block g head aN aL stuck reach (apart b reach)
  have ⟨cycle,lb⟩ := (extend_or_quotient_cycle g simple aN aL sz).resolve_left stuck
  exact ⟨A,C,shape,head,hc,lc,stuck,fun b m => ⟨apart b m,thick b m⟩,cycle,
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 lb) 1).trans
      (dense_size g A _ (head_mem head) apart thick)⟩

/-- The obstruction can be detected on the static subgraph of quotient blocks
with at least four vertices in the prescribed path prefix. -/
theorem thick_prefix_cycle [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {p : List α} (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (support : ∀ v,v∈p ↔ v≠B.f 0) (last : p.getLast?=some (B.f 2)) :
    TerminalRepair e p (B.f 0) ∨
      ∃ A C : List α, p=A.reverse++C ∧ A.head?=some (B.f 4) ∧
        C.head?=some (B.f 3) ∧ C.getLast?=some (B.f 2) ∧
        4*g.quotientGraph.girth+1≤A.length ∧
        ∃ i, ∃ u : (g.quotientGraph.induce {b | b≠g.block (B.f 4) ∧ FourIn g A b}).Walk i i,
          u.IsCycle := by
  classical
  by_cases h : TerminalRepair e p (B.f 0)
  · exact .inl h
  obtain ⟨A,C,eqv,hA,hC,tC,_,thick,⟨i,w,cyc⟩,length⟩ :=
    punctured_dense_cycle g simple B nd legal support last h
  let f := g.quotientGraph.induceHomOfLE
    (show g.tipBlocks A ⊆ {b | b≠g.block (B.f 4) ∧ FourIn g A b} from fun b hb => thick b hb)
  exact .inr ⟨A,C,eqv,hA,hC,tC,length,_,w.map f.toHom,cyc.map f.injective⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.four_in_trapped_block
#print axioms CubicTrap.PentagonFactor.punctured_dense_cycle
#print axioms CubicTrap.PentagonFactor.thick_prefix_cycle
