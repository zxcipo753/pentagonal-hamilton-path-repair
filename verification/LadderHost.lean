import CyclicLadder

/-! Regularity, connectivity and transitivity of the concrete cyclic ladders. -/
namespace CubicTrap.Alternating.CyclicLadder

open private rung_rung back_step step_back step_rung cast_ne_zero from CyclicLadder
variable {m : ℕ}

private theorem no_loop (hm : 3 ≤ m) (σ : ZMod m → Bool) (x : Vertex m) :
    adj σ x x ≠ true := by
  intro h
  rcases (adj_iff ..).mp h with h|h|h
  · have hs := congrArg Prod.snd h
    change x.2 = !x.2 at hs
    cases hr : x.2 <;> simp [hr] at hs
  · have hs := congrArg Prod.fst h
    change x.1 = x.1+1 at hs
    have h₁ : (1 : ZMod m) ≠ 0 := by simpa only [Nat.cast_one] using (@cast_ne_zero m 1 (by decide) (by omega))
    exact h₁ (by linear_combination -hs)
  · have hs := congrArg Prod.fst h
    change x.1 = x.1-1 at hs
    have h₁ : (1 : ZMod m) ≠ 0 := by simpa only [Nat.cast_one] using (@cast_ne_zero m 1 (by decide) (by omega))
    exact h₁ (by linear_combination hs)

def graph (hm : 3 ≤ m) (σ : ZMod m → Bool) : SimpleGraph (Vertex m) where
  Adj x y := adj σ x y = true
  symm := symm σ
  loopless := no_loop hm σ

instance (hm : 3 ≤ m) (σ : ZMod m → Bool) : DecidableRel (graph hm σ).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem degree_three (hm : 3 ≤ m) [NeZero m] (σ : ZMod m → Bool) (x : Vertex m) :
    (graph hm σ).degree x = 3 := by
  have hn : (graph hm σ).neighborFinset x = {rung x,step σ x,back σ x} := by
    ext y
    simp [graph,adj]
  have one : (1 : ZMod m) ≠ 0 := by simpa only [Nat.cast_one] using (@cast_ne_zero m 1 (by decide) (by omega))
  have two : (2 : ZMod m) ≠ 0 := by simpa only [Nat.cast_ofNat] using (@cast_ne_zero m 2 (by decide) (by omega))
  have h₁ : rung x ≠ step σ x := by
    intro he; have hf := congrArg Prod.fst he
    change x.1 = x.1+1 at hf
    exact one (by linear_combination -hf)
  have h₂ : rung x ≠ back σ x := by
    intro he; have hf := congrArg Prod.fst he
    change x.1 = x.1-1 at hf
    exact one (by linear_combination hf)
  have h₃ : step σ x ≠ back σ x := by
    intro he; have hf := congrArg Prod.fst he
    change x.1+1 = x.1-1 at hf
    exact two (by linear_combination hf)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  simp [h₁,h₂,h₃]

private theorem generated (hm : 3 ≤ m) (σ : ZMod m → Bool) (x y : Vertex m)
    (P : Vertex m → Prop) (h : P x) (hs : ∀ z, P z → P (step σ z))
    (hr : ∀ z, P z → P (rung z)) : P y := by
  letI : NeZero m := ⟨by omega⟩
  have many (i : ℕ) : ∃ z : Vertex m, z.1 = x.1+(i:ZMod m) ∧ P z := by
    induction i with
    | zero => exact ⟨x,by simp,h⟩
    | succ i ih =>
      obtain ⟨z,hz,hP⟩ := ih
      exact ⟨step σ z,by simp [step,hz,Nat.cast_succ,add_assoc],hs z hP⟩
  obtain ⟨z,hz,hP⟩ := many (y.1-x.1).val
  have he : z.1 = y.1 := by simpa using hz
  by_cases eq : z.2=y.2
  · exact (Prod.ext he eq : z=y) ▸ hP
  · have heq : rung z=y := by
      refine Prod.ext (show (rung z).1=y.1 from he) ?_
      change (!z.2) = y.2
      cases h₁ : z.2 <;> cases h₂ : y.2 <;> simp_all
    exact heq ▸ hr _ hP

theorem connected (hm : 3 ≤ m) (σ : ZMod m → Bool) : (graph hm σ).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,false),fun y => ?_⟩
  apply generated hm σ (0,false) y _ SimpleGraph.Reachable.rfl
  · exact fun z h => h.trans (SimpleGraph.Adj.reachable (G := graph hm σ) ((adj_iff ..).mpr (.inr (.inl rfl))))
  · exact fun z h => h.trans (SimpleGraph.Adj.reachable (G := graph hm σ) ((adj_iff ..).mpr (.inl rfl)))

private theorem back_rung (σ : ZMod m → Bool) (z : Vertex m) : back σ (rung z) = rung (back σ z) := by
  have h := congrArg (back σ) (step_rung σ (back σ z))
  simpa only [back_step,step_back] using h.symm

private theorem rung_edge (σ : ZMod m → Bool) {x y : Vertex m} (he : adj σ x y = true) :
    adj σ (rung x) (rung y) = true := by
  rcases (adj_iff ..).mp he with rfl|rfl|rfl
  · exact (adj_iff ..).mpr (.inl rfl)
  · exact (adj_iff ..).mpr (.inr (.inl (step_rung ..).symm))
  · exact (adj_iff ..).mpr (.inr (.inr (back_rung ..).symm))

private theorem step_edge (σ : ZMod m → Bool) {x y : Vertex m} (he : adj σ x y = true) :
    adj σ (step σ x) (step σ y) = true := by
  rcases (adj_iff ..).mp he with rfl|rfl|rfl
  · exact (adj_iff ..).mpr (.inl (step_rung ..))
  · exact (adj_iff ..).mpr (.inr (.inl rfl))
  · exact (adj_iff ..).mpr (.inr (.inr (by simp [step_back,back_step])))
private theorem back_edge (σ : ZMod m → Bool) {x y : Vertex m} (he : adj σ x y = true) :
    adj σ (back σ x) (back σ y) = true := by
  rcases (adj_iff ..).mp he with rfl|rfl|rfl
  · exact (adj_iff ..).mpr (.inl (back_rung ..))
  · exact (adj_iff ..).mpr (.inr (.inl (by simp [back_step,step_back])))
  · exact (adj_iff ..).mpr (.inr (.inr rfl))

private def rungIso (hm : 3 ≤ m) (σ : ZMod m → Bool) : graph hm σ ≃g graph hm σ where
  toFun := rung
  invFun := rung
  left_inv := rung_rung
  right_inv := rung_rung
  map_rel_iff' := by
    intro x y
    change adj σ (rung x) (rung y) = true ↔ adj σ x y = true
    exact ⟨fun h => by simpa only [rung_rung] using rung_edge σ h,rung_edge σ⟩

private def stepIso (hm : 3 ≤ m) (σ : ZMod m → Bool) : graph hm σ ≃g graph hm σ where
  toFun := step σ
  invFun := back σ
  left_inv := back_step σ
  right_inv := step_back σ
  map_rel_iff' := by
    intro x y
    change adj σ (step σ x) (step σ y) = true ↔ adj σ x y = true
    exact ⟨fun h => by simpa only [back_step] using back_edge σ h,step_edge σ⟩

theorem vertex_transitive (hm : 3 ≤ m) (σ : ZMod m → Bool) (x y : Vertex m) :
    ∃ f : graph hm σ ≃g graph hm σ, f x = y := by
  apply generated hm σ x y (fun z => ∃ f : graph hm σ ≃g graph hm σ, f x=z)
  · exact ⟨(SimpleGraph.Iso.refl : graph hm σ ≃g graph hm σ),rfl⟩
  · rintro z ⟨f,rfl⟩
    exact ⟨f.trans (stepIso hm σ),rfl⟩
  · rintro z ⟨f,rfl⟩
    exact ⟨f.trans (rungIso hm σ),rfl⟩

theorem order (m : ℕ) [NeZero m] : Fintype.card (Vertex m) = 2*m := by
  simp [Vertex,Nat.mul_comm]

end CubicTrap.Alternating.CyclicLadder
#print axioms CubicTrap.Alternating.CyclicLadder.degree_three
#print axioms CubicTrap.Alternating.CyclicLadder.vertex_transitive
#print axioms CubicTrap.Alternating.CyclicLadder.connected
