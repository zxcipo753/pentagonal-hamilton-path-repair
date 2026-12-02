import PentPortUnique
import PentQuiet

namespace CubicTrap.PentEscape
open Posa Alternating
variable {α : Type} {e : α → α → Bool} {m : α → α} {k j n a : ℕ} {p q r : List α}

theorem RightRun.lower (h : RightRun e m k n p q) (low : j ≤ k) :
    RightRun e m j n p q := by
  induction h with
  | start s => exact .start (low.trans s)
  | step _ mv s ih => exact .step ih mv (low.trans s)

theorem RightRun.finish (h : RightRun e m k n p q) : k ≤ matchCount m q := by
  cases h <;> assumption

theorem RightRun.append (h : RightRun e m k n p q) (t : RightRun e m k a q r) :
    RightRun e m k (n+a) p r := by
  induction t with
  | start => exact h
  | step _ mv s ih => exact .step (ih h) mv s

end CubicTrap.PentEscape

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

theorem Quiet.run {p q : List α} (h : Quiet g p q) :
    ∃ n, RightRun e g.mate (matchCount g.mate p) n p q := by
  induction h with
  | refl => exact ⟨0,.start le_rfl⟩
  | tail prior mv ih =>
    obtain ⟨n,run⟩ := ih
    have score := congrArg Multiset.card ((Quiet.signature prior).trans mv.2)
    simp only [matching_card] at score
    exact ⟨n+1,.step run mv.1 score.le⟩

theorem Cross.score {p q : List α} {u : α} (cross : Cross g p q u) :
    matchCount g.mate q = matchCount g.mate p + 1 ∨
    matchCount g.mate p = matchCount g.mate q + 1 := by
  rcases cross.kind with ⟨_,_,_,gain,_⟩|⟨_,_,_,loss,_⟩
  · exact Or.inl (by simpa only [Multiset.card_add,matching_card,Multiset.card_singleton] using congrArg Multiset.card gain)
  · exact Or.inr (by simpa only [Multiset.card_add,matching_card,Multiset.card_singleton] using congrArg Multiset.card loss)

/-- Arbitrarily many neutral rotations followed by a crossing lower the
score floor by at most one relative to the starting path. -/
theorem route_cost {p r t : List α} {u : α} (h : Quiet g p r) (cross : Cross g r t u) :
    ∃ n, RightRun e g.mate (matchCount g.mate p-1) n p t := by
  obtain ⟨n,run⟩ := h.run
  have eqv := congrArg Multiset.card h.signature
  simp only [matching_card] at eqv
  have s := cross.score
  exact ⟨n+1,.step (run.lower (Nat.sub_le ..)) cross.move (by omega)⟩

/-- A second route may start at any state reached by the first. The two
permitted temporary losses add with respect to the original score. -/
theorem append_relative {p q r : List α} {a b n j : ℕ}
    (first : RightRun e g.mate (matchCount g.mate p-a) n p q)
    (next : RightRun e g.mate (matchCount g.mate q-b) j q r) :
    RightRun e g.mate (matchCount g.mate p-(a+b)) (n+j) p r := by
  have f := first.finish
  exact (first.lower (by omega)).append (next.lower (by omega))

theorem append_route {p q r t : List α} {u : α} {d n : ℕ}
    (first : RightRun e g.mate (matchCount g.mate p-d) n p q)
    (quiet : Quiet g q r) (cross : Cross g r t u) :
    ∃ k, RightRun e g.mate (matchCount g.mate p-(d+1)) k p t := by
  obtain ⟨j,nxt⟩ := route_cost quiet cross
  exact ⟨n+j,append_relative first nxt⟩

/-- Exactly d crossings, with a rooted neutral segment before each. -/
inductive Crossings (g : Frame α ι e) (p : List α) : ℕ → List α → Prop where
  | start : Crossings g p 0 p
  | step {n q r t u} : Crossings g p n q → Quiet g q r → Cross g r t u →
      Crossings g p (n+1) t

theorem Crossings.floor {p q : List α} {d} (h : Crossings g p d q) :
    ∃ n, RightRun e g.mate (matchCount g.mate p-d) n p q := by
  induction h with
  | start => exact ⟨0,.start (by omega)⟩
  | step _ quiet cross ih =>
    obtain ⟨_,first⟩ := ih
    exact append_route first quiet cross

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.Crossings.floor
