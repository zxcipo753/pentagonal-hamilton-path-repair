import PuncturedFull

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private rim_blocks from PentFourLocal
open private dense_size head_mem from PuncturedDensity
variable {α ι : Type} {e : α → α → Bool}

/-- Every reachable tip contributes its own port and both rim neighbours,
also when it belongs to the fixed root's pentagon. -/
private theorem three_at_tip (g : Frame α ι e) {A : List α}
    (stuck : ¬CanGrowRight e A) {c : ι} (hit : c∈g.tipBlocks A) :
    ∃f : Fin 3 ↪ α, ∀j,f j∈A ∧ g.block (f j)=c := by
  obtain ⟨q,z,run,last,row⟩ := hit
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have inA (i) (adj : e (B.f 0) (B.f i)=true) : B.f i∈A := by
    by_contra no
    exact stuck ⟨q,z,_,run,last,no,zero ▸ adj⟩
  have a : B.f 0∈A := zero.symm ▸ (reach_perm run.reach).mem_iff.mp (List.mem_of_getLast? last)
  have b := inA 1 ((B.adj ..).mpr (.inr (.inl rfl)))
  have d := inA 4 ((B.adj ..).mpr (.inl rfl))
  let f : Fin 3 → Fin 5 := ![0,1,4]
  have inj : Function.Injective f := by decide
  exact ⟨⟨fun i => B.f (f i),B.f.injective.comp inj⟩,fun j =>
    ⟨by fin_cases j <;> first | exact a | exact b | exact d,
     (rim_blocks g B _).trans ((congrArg g.block zero).trans row)⟩⟩

/-- A trapped rooted path in a pentagonal truncation occupies four vertices
per reachable block except that its root's block can cost one vertex less.
This bound allows the root's block itself to be reachable. -/
theorem rooted_trap_density [Finite ι] (g : Frame α ι e) {A : List α} {w : α}
    (head : A.head?=some w) (nd : A.Nodup) (leg : A.Chain' (fun x y => e x y=true))
    (stuck : ¬CanGrowRight e A) :
    4*Nat.card (g.tipBlocks A)≤A.length+1 := by
  classical
  let T := g.tipBlocks A
  letI := Fintype.ofFinite T
  by_cases root : g.block w∈T
  · let R := {b : T // b.val ≠g.block w}
    letI := Fintype.ofFinite R
    obtain ⟨F,hF⟩ := three_at_tip g stuck root
    choose E hE using (show ∀ b : R, FourIn g A b.1.val from fun b =>
      four_in_trapped_block g head nd leg stuck b.val.property b.property)
    let send : Fin 3 ⊕ (R × Fin 4) → A.toFinset
      | .inl j => ⟨F j, List.mem_toFinset.mpr (hF j).1⟩
      | .inr (b,j) => ⟨E b j, List.mem_toFinset.mpr (hE b j).1⟩
    have inj : Function.Injective send := by
      rintro (i|⟨b,i⟩) (j|⟨c,j⟩) eqv
      · exact congrArg Sum.inl (F.injective (congrArg Subtype.val eqv))
      · have u : F i=E c j := congrArg Subtype.val eqv
        exact (c.property (((hE c j).2.symm.trans (congrArg g.block u.symm)).trans (hF i).2)).elim
      · have u : E b i=F j := congrArg Subtype.val eqv
        exact (b.property (((hE b i).2.symm.trans (congrArg g.block u)).trans (hF j).2)).elim
      · have u : E b i=E c j := congrArg Subtype.val eqv
        have bc : b=c := Subtype.ext (Subtype.ext (((hE b i).2.symm.trans (congrArg g.block u)).trans (hE c j).2))
        obtain rfl := bc
        exact congrArg (fun k => Sum.inr (b,k)) ((E b).injective u)
    have count := Fintype.card_le_of_injective send inj
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at count
    let assign (b : T) : Option R := if h : b.val=g.block w then none else some ⟨b,h⟩
    have injA : Function.Injective assign := by
      intro b c eqv
      by_cases h : b.val=g.block w <;> by_cases j : c.val=g.block w
      · exact Subtype.ext (h.trans j.symm)
      · simp [assign,h,j] at eqv
      · simp [assign,h,j] at eqv
      · change (if m : b.val=g.block w then none else some (⟨b,m⟩ : R)) = (if m : c.val=g.block w then none else some (⟨c,m⟩ : R)) at eqv
        rw [dif_neg h,dif_neg j] at eqv
        exact congrArg Subtype.val (Option.some.inj eqv)
    have countT := Fintype.card_le_of_injective assign injA
    rw [Fintype.card_option] at countT
    change 4*Nat.card T≤_
    rw [Nat.card_eq_fintype_card]
    have le := A.toFinset_card_le
    omega
  · have apart (i) (h : i∈g.tipBlocks A) : i≠g.block w := fun he => root (he ▸ h)
    have low := dense_size g A w (head_mem head) apart
      (fun i hit => four_in_trapped_block g head nd leg stuck hit (apart i hit))
    omega

theorem rooted_girth_obstruction [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {A : List α} {w : α} (head : A.head?=some w) (nd : A.Nodup)
    (leg : A.Chain' (fun x y => e x y=true)) (sz : 2≤A.length) (stuck : ¬CanGrowRight e A) :
    (∃i, ∃t : (g.quotientGraph.induce (g.tipBlocks A)).Walk i i, t.IsCycle) ∧
      4*g.quotientGraph.girth≤A.length+1 := by
  obtain ⟨cyc,low⟩ := (extend_or_quotient_cycle g simple nd leg sz).resolve_left stuck
  exact ⟨cyc,(Nat.mul_le_mul_left 4 low).trans (rooted_trap_density g head nd leg stuck)⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rooted_girth_obstruction
