import HoleSubdivision
import HoleExchange
import HoleSealed

namespace CubicTrap.HoleSubdivision
open Posa PosaExchange SharpRepair
variable {α β : Type} {μ : Sym2 α → Option β}
variable {core : α → α → Bool} {raw : Tag α β → Tag α β → Bool}

/-- Chords available on the core without traversing any subdivided edge. -/
def freeChord (μ : Sym2 α → Option β) (core : α → α → Bool) (x y : α) : Bool :=
  core x y && (μ s(y,x)).isNone

def markedEnd (p : List (Tag α β)) : Prop :=
  ∃ m : β, p.head? = some (.inr m) ∨ p.getLast? = some (.inr m)

def exposed (raw : Tag α β → Tag α β → Bool) (p : List (Tag α β)) : Prop :=
  ∃ q, Reach raw p q ∧ markedEnd q

private theorem lift_free {p q : List α} (lift : ∀ z x, core z x=true → μ s(x,z)=none →
    raw (.inl z) (.inl x)=true) (mv : q ∈ rightMoves (freeChord μ core) p) :
    p=q ∨ expand μ q ∈ rightMoves raw (expand μ p) ∨
      ∃ r ∈ rightMoves raw (expand μ p), ∃ m : β, r.getLast?=some (.inr m) := by
  rw [rightMoves] at mv
  cases last : p.getLast? with
  | none => simp [last] at mv
  | some z =>
    rw [last] at mv
    obtain ⟨l,x,t,rfl,arc,rfl⟩ := turnsFrom_iff.mp mv
    cases t with
    | nil => exact Or.inl rfl
    | cons y t =>
      have tail : (y::t).getLast?=some z := by simpa using last
      have info : core z x = true ∧ (μ s(x,z)).isNone = true := by simpa only [freeChord,Bool.and_eq_true] using arc
      have free := Option.isNone_iff_eq_none.mp info.2
      have step := lift_pivot μ raw l x y z t tail free (lift _ _ info.1 free)
      cases h : μ s(x,y) with
      | none => exact .inr (.inl (by simpa [link,h] using step))
      | some m =>
        exact .inr (.inr ⟨_,step,m,by simp [link,h]⟩)

/-- A whole two-ended core trajectory lifts step by step up to the first cut
of a marked edge, which already exposes a subdivision vertex. -/
theorem replay {p q : List α} (lift : ∀ z x, core z x=true → μ s(x,z)=none →
    raw (.inl z) (.inl x)=true) (r : Reach (freeChord μ core) p q) :
    Reach raw (expand μ p) (expand μ q) ∨ exposed raw (expand μ p) := by
  induction r with
  | start => exact .inl .start
  | right h mv ih =>
    rcases ih with prior|success
    · rcases lift_free lift mv with eqv|actual|⟨s,m,mk,tip⟩
      · exact .inl (eqv ▸ prior)
      · exact .inl (.right prior actual)
      · exact .inr ⟨s,.right prior m,mk,.inr tip⟩
    · exact .inr success
  | left h mv ih =>
    rcases ih with prior|success
    · rcases lift_free lift mv with eqv|actual|⟨s,m,mk,tip⟩
      · rw [←eqv,List.reverse_reverse]
        exact .inl prior
      · rw [expand_reverse] at actual ⊢
        exact .inl (.left prior actual)
      · rw [expand_reverse] at m
        exact .inr ⟨s.reverse,.left prior m,mk,.inl (by simpa using tip)⟩
    · exact .inr success

/-- An exchange between two core orderings with all marked edges retained
lifts with precisely the original simultaneous budget. -/
theorem sealed_exchange_replay {p a b q : List α} {k : ℕ}
    (lift : ∀ z x, core z x=true → μ s(x,z)=none → raw (.inl z) (.inl x)=true)
    (before : Reach (freeChord μ core) p a) (cut : AtMost k a b)
    (sig : marked μ (edges a)=marked μ (edges b))
    (after : Reach (freeChord μ core) b q) :
    exposed raw (expand μ p) ∨
      (Reach raw (expand μ p) (expand μ a) ∧ AtMost k (expand μ a) (expand μ b) ∧
        (Reach raw (expand μ b) (expand μ q) ∨ exposed raw (expand μ b))) := by
  rcases replay lift before with a|found
  · exact .inr ⟨a,expand_budget μ sig cut,replay lift after⟩
  · exact .inl found

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.sealed_exchange_replay
