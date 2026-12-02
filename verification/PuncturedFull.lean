import PuncturedDensity
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.Alternating.pivot_balance_right from FrontGain
open private rim_blocks from PentFourLocal
open private forced_two impossible_end from PentSaturation
open private head_mem from PuncturedDensity
variable {α ι : Type} {e : α → α → Bool}

/-- Every step increases the matching count by exactly one with the same
root fixed. The trace records both the prescribed path and its length. -/
inductive GainRoute (g : Frame α ι e) (A : List α) : ℕ → List α → Prop where
  | start : GainRoute g A 0 A
  | step {n p q} : GainRoute g A n p → q∈rightMoves e p →
      matchCount g.mate p+1=matchCount g.mate q → GainRoute g A (n+1) q

theorem GainRoute.rooted {g : Frame α ι e} {A q n} (h : GainRoute g A n q) : Rooted e A q := by
  induction h with
  | start => exact .refl
  | step _ m _ ih => exact ih.tail m

theorem GainRoute.score {g : Frame α ι e} {A q n} (h : GainRoute g A n q) :
    matchCount g.mate A+n=matchCount g.mate q := by
  induction h with
  | start => simp
  | step _ _ inc ih => omega

/-- A fixed-root trapped path whose end can never visit its root block
has a reachable endpoint block containing all five vertices. -/
theorem gain_route_to_full_block (g : Frame α ι e) {A : List α} {r : α} (ar : A.head?=some r)
    (nd : A.Nodup) (legal : A.Chain' (fun x y => e x y=true)) (bad : ¬CanGrowRight e A)
    (apart : ∀ b∈g.tipBlocks A, b≠g.block r) :
    ∃ n q z, GainRoute g A n q ∧ n≤A.length/2-matchCount g.mate A ∧
      q.getLast?=some z ∧ ∃ f : Fin 5 ↪ α, ∀ i,f i∈A ∧ g.block (f i)=g.block z := by
  classical
  let states := A.permutations.toFinset.filter (fun q => ∃ n, GainRoute g A n q)
  have belongs (t : List α) : t∈states ↔ ∃ n, GainRoute g A n t := by
    simp only [states,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun ⟨n,h⟩ => ⟨reach_perm h.rooted.reach,n,h⟩⟩
  obtain ⟨q,tq,maximal⟩ := states.exists_max_image (matchCount g.mate) ⟨A,(belongs A).mpr ⟨0,.start⟩⟩
  obtain ⟨n,path⟩ := (belongs q).mp tq
  have run := path.rooted
  have perm := reach_perm run.reach
  have qnd := perm.nodup_iff.mpr nd
  have qleg := reach_path g.symm legal run.reach
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (show q≠[] by
    rintro rfl; have x := run.head.trans ar; contradiction))
  have covers {x} (edge : e z x=true) : x∈q := by
    by_contra no
    exact bad ⟨q,z,x,run,hz,fun mem => no (perm.mem_iff.mpr mem),edge⟩
  have used : Uses q z (g.mate z) := by
    by_contra unused
    have ed := (g.adj z (g.mate z)).mpr (.inl rfl)
    have ne : g.mate z ≠ z := fun eqv => g.outside z (congrArg g.block eqv)
    obtain ⟨u,y,m,uy,bal⟩ := CubicTrap.Alternating.pivot_balance_right hz (covers ed) ne ed
    have gain := matchCount_gain g.mate g.invol bal (g.invol z) (by
      rw [g.invol z]; rintro rfl; exact unused (uses_symm uy))
    have bound := maximal u ((belongs u).mpr ⟨n+1,path.step m (by omega)⟩)
    omega
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=g.block z := (rim_blocks g B i).trans (congrArg g.block zero)
  have acc : g.block z∈g.tipBlocks A := ⟨q,z,run,hz,rfl⟩
  have nozero (i : Fin 5) (u : Uses q (B.f i) (B.f 0)) : False :=
    impossible_end qnd (B.external 0 i) (zero.symm ▸ used) (uses_symm u) (.inr (zero.symm ▸ hz))
  have inside {i : Fin 5} (ne : i≠0) : ¬IsEnd q (B.f i) := by
    rintro (hr|ht)
    · exact apart _ acc ((row i).symm.trans (congrArg g.block (Option.some.inj (hr.symm.trans (run.head.trans ar)))))
    · exact ne (B.f.injective ((Option.some.inj (ht.symm.trans hz)).trans zero.symm))
  have m1 := covers (zero ▸ (show e (B.f 0) (B.f 1)=true from (B.adj ..).mpr (.inr (.inl rfl))))
  have m4 := covers (zero ▸ (show e (B.f 0) (B.f 4)=true from (B.adj ..).mpr (.inl rfl)))
  have adj2 := (forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) qnd m1 (inside (by decide : (1:Fin 5)≠0)) (by
    intro c uc
    rcases (B.adj 1 _).mp (uses_legal g.symm qleg uc) with h|h|h
    · exact (nozero 1 (h ▸ uc)).elim
    · exact .inl h
    · exact .inr h)).1
  have adj3 := (forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) qnd m4 (inside (by decide : (4:Fin 5)≠0)) (by
    intro c uc
    rcases (B.adj 4 _).mp (uses_legal g.symm qleg uc) with h|h|h
    · exact .inl h
    · exact (nozero 4 (h ▸ uc)).elim
    · exact .inr h)).1
  have length := perm.length_eq
  have full := matchCount_double_le g.mate g.invol q qnd
  have score := path.score
  refine ⟨n,q,z,path,by omega,hz,B.f,fun i => ⟨perm.mem_iff.mp ?_,row i⟩⟩
  fin_cases i
  · exact zero.symm ▸ List.mem_of_getLast? hz
  · exact m1
  · exact uses_mem (uses_symm adj2)
  · exact uses_mem (uses_symm adj3)
  · exact m4

theorem rooted_full_block (g : Frame α ι e) {A : List α} {r : α} (ar : A.head?=some r)
    (nd : A.Nodup) (legal : A.Chain' (fun x y => e x y=true)) (bad : ¬CanGrowRight e A)
    (apart : ∀ b∈g.tipBlocks A, b≠g.block r) :
    ∃ b∈g.tipBlocks A, ∃ f : Fin 5 ↪ α, ∀ i,f i∈A ∧ g.block (f i)=b := by
  obtain ⟨_,q,z,route,_,hz,f,hf⟩ := gain_route_to_full_block g ar nd legal bad apart
  exact ⟨_,⟨q,z,route.rooted,hz,rfl⟩,f,hf⟩

private theorem dense_size_plus [Finite ι] (g : Frame α ι e) (A : List α) (w : α) (wm : w∈A)
    (apart : ∀ i∈g.tipBlocks A, i≠g.block w) (rich : ∀ i∈g.tipBlocks A, FourIn g A i)
    (one : ∃ b∈g.tipBlocks A, ∃ f : Fin 5 ↪ α, ∀ i,f i∈A ∧ g.block (f i)=b) :
    4 * Nat.card (g.tipBlocks A) + 2 ≤ A.length := by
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
  let send : (Fin 2 ⊕ (g.tipBlocks A × Fin 4)) → A.toFinset
    | .inl i => if i=0 then ⟨w,List.mem_toFinset.mpr wm⟩ else ⟨f j,List.mem_toFinset.mpr (hf j).1⟩
    | .inr (c,i) => ⟨F c i,List.mem_toFinset.mpr (hF c i).1⟩
  have diff : w≠f j := fun eqv => apart b₀ mem₀ ((hf j).2.symm.trans (congrArg g.block eqv.symm))
  have diffR (c : g.tipBlocks A) (i : Fin 4) : w≠F c i := fun eqv =>
    apart _ c.property ((hF c i).2.symm.trans (congrArg g.block eqv.symm))
  have diffF (c : g.tipBlocks A) (i : Fin 4) : f j≠F c i := by
    intro eqv
    have cb : c=b := Subtype.ext (((hF c i).2.symm.trans (congrArg g.block eqv.symm)).trans (hf j).2)
    subst c; exact fresh i eqv
  have inj : Function.Injective send := by
    rintro (i|⟨b₁,i⟩) (k|⟨c,k⟩) eqv
    · fin_cases i <;> fin_cases k <;> first | rfl | exact (diff (congrArg Subtype.val eqv)).elim | exact (diff (congrArg Subtype.val eqv.symm)).elim
    · fin_cases i <;> first | exact (diffR c k (congrArg Subtype.val eqv)).elim | exact (diffF c k (congrArg Subtype.val eqv)).elim
    · fin_cases k <;> first | exact (diffR b₁ i (congrArg Subtype.val eqv.symm)).elim | exact (diffF b₁ i (congrArg Subtype.val eqv.symm)).elim
    · have ee : F b₁ i=F c k := congrArg Subtype.val eqv
      have bc : b₁=c := Subtype.ext (((hF b₁ i).2.symm.trans (congrArg g.block ee)).trans (hF c k).2)
      obtain rfl := bc
      exact congrArg (fun t => Sum.inr (b₁,t)) ((F b₁).injective ee)
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at bound
  rw [Nat.card_eq_fintype_card,mul_comm]
  have upper := A.toFinset_card_le
  omega

/-- The punctured prefix obstruction with simultaneous witnesses: the same
prefix is trapped, supplies four vertices per reachable block and a full
block along a bounded gain route, and realizes both cardinality bounds. -/
theorem punctured_full_block [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    {p : List α} (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (support : ∀ v,v∈p ↔ v≠B.f 0) (last : p.getLast?=some (B.f 2)) (fail : ¬TerminalRepair e p (B.f 0)) :
    ∃ A C : List α, p=A.reverse++C ∧ A.head?=some (B.f 4) ∧ C.head?=some (B.f 3) ∧
      C.getLast?=some (B.f 2) ∧ ¬CanGrowRight e A ∧
      (∀ b∈g.tipBlocks A, b≠g.block (B.f 4) ∧ FourIn g A b) ∧
      (∃ i, ∃ w : (g.quotientGraph.induce (g.tipBlocks A)).Walk i i, w.IsCycle) ∧
      (∃ n q z, GainRoute g A n q ∧ n≤A.length/2-matchCount g.mate A ∧
        q.getLast?=some z ∧ ∃ f : Fin 5 ↪ α, ∀ i,f i∈A ∧ g.block (f i)=g.block z) ∧
      g.quotientGraph.girth≤Nat.card (g.tipBlocks A) ∧
      4*Nat.card (g.tipBlocks A)+2≤A.length ∧ 4*g.quotientGraph.girth+2≤A.length := by
  obtain ⟨A,C,eqv,hA,hC,tail,stuck,thick,cycle,_⟩ :=
    punctured_dense_cycle g simple B nd legal support last fail
  have n := (eqv ▸ nd)
  have aN := List.nodup_reverse.mp (List.nodup_append.mp n).1
  have aL := (List.chain'_reverse.mp (List.chain'_append.mp (eqv ▸ legal)).1).imp
    (fun _ _ adj => g.symm _ _ adj)
  have apart := fun b hb => (thick b hb).1
  obtain ⟨k,q,z,route,bound,hz,f,full⟩ := gain_route_to_full_block g hA aN aL stuck apart
  have atBlock : g.block z∈g.tipBlocks A := ⟨q,z,route.rooted,hz,rfl⟩
  have count := dense_size_plus g A _ (head_mem hA) apart (fun b hb => (thick b hb).2)
    ⟨g.block z,atBlock,f,full⟩
  have sz : 2≤A.length := by omega
  have lb := ((extend_or_quotient_cycle g simple aN aL sz).resolve_left stuck).2
  exact ⟨A,C,eqv,hA,hC,tail,stuck,thick,cycle,⟨k,q,z,route,bound,hz,f,full⟩,lb,count,
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 lb) 2).trans count⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rooted_full_block
#print axioms CubicTrap.PentagonFactor.punctured_full_block
#print axioms CubicTrap.PentagonFactor.gain_route_to_full_block
