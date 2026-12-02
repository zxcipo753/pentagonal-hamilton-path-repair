import MixedWordRegions

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes HaarPentagon
variable {α ι : Type} {e : α→α→Bool}

def SaturatedAt (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop) (T : List α) :=
  G T ∧ ∀j, Uses T (C.f j) (g.mate (C.f j))

private theorem retain_tip (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop)
    {P Q : List α} (nd : P.Nodup) (leg : EdgeChain e P) (initial : anchored g C G P)
    (go : GuardedTurns e (SaturatedAt g C G) P Q) :
    GuardedTurns e (anchored g C G) P Q ∧ anchored g C G Q := by
  induction go with
  | refl => exact ⟨.refl,initial⟩
  | tail run step ih =>
    obtain ⟨z,last⟩:=ih.2.2.1
    have h:=saturated_end_persists g C ((reach_perm (GuardedTurns.reach run)).nodup_iff.mpr nd)
      (reach_path g.symm leg (GuardedTurns.reach run)) last ih.2.2.2 step.2.2 step.1
    have full : anchored g C G _:=⟨step.2.1,h,step.2.2⟩
    exact ⟨ih.1.tail ⟨step.1,full⟩,full⟩

/-- All rotations at either end are allowed. Saturation is required
through the approach, and G may reserve a matching edge outside the block. -/
theorem two_ended_word_obstruction (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop)
    {P : List α} (nd : P.Nodup) (lg : EdgeChain e P) (initial : anchored g C G P) :
    let R:=GuardedTurns e (SaturatedAt g C G) P
    (∃Q i,R Q ∧ portOrder C Q=wordOf (stateWord i) ∧ region i=0 ∧ MateAccess g Q (C.f 0)) ∨
    (∃r : Fin 4,r≠0 ∧ ∀Q,R Q → ∃i,region i=r ∧ portOrder C Q=wordOf (stateWord i)) := by
  dsimp only
  rcases mixed_exit_or_region g C G nd lg initial with ⟨Q,i,r,word,eligible,access⟩|⟨j,n,restricted⟩
  · left; refine ⟨Q,i,?_,word,eligible,access⟩
    clear word access
    induction r with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail ⟨st.1,st.2.1,st.2.2.2⟩
  · exact .inr ⟨j,n,fun Q run => restricted Q (retain_tip g C G nd lg initial run).1⟩

theorem exit_of_fifteen_words (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop)
    {P : List α} (nd : P.Nodup) (lg : EdgeChain e P) (initial : anchored g C G P)
    (words : Finset (Fin 40)) (size : 15≤words.card)
    (seen : ∀i∈words, ∃Q, GuardedTurns e (SaturatedAt g C G) P Q ∧
      portOrder C Q=wordOf (stateWord i)) :
    ∃Q, GuardedTurns e (SaturatedAt g C G) P Q ∧ MateAccess g Q (C.f 0) := by
  classical
  rcases two_ended_word_obstruction g C G nd lg initial with ⟨Q,_,r,_,_,access⟩|⟨j,away,all⟩
  · exact ⟨Q,r,access⟩
  · have inj : Function.Injective (fun i => wordOf (stateWord i)) := by decide
    have sub : words⊆Finset.univ.filter (fun i => region i=j) := by
      intro i hi
      obtain ⟨Q,r,w⟩:=seen i hi
      obtain ⟨k,zone,order⟩:=all Q r
      have same := inj (w.symm.trans order)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same ▸ zone⟩
    have high := Finset.card_le_card sub
    rw [region_sizes] at high
    have small : ∀r : Fin 4,r≠0 → (![20,2,4,14] : Fin 4 → ℕ) r≤14 := by decide
    exact False.elim (by have := small j away; omega)
end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.two_ended_word_obstruction
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.exit_of_fifteen_words
