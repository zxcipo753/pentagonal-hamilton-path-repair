import LadderDegree
import LadderCompletion

namespace CubicTrap.Alternating
open Posa

/-- A cubic graph with a specified spanning four-cycle factor. The two
alternating square involutions are denoted H,V and the external matching M. -/
structure SquareSystem {α : Type} (e : α → α → Bool) where
  H : α → α
  V : α → α
  M : α → α
  involH : Function.Involutive H
  involV : Function.Involutive V
  involM : Function.Involutive M
  comm : Function.Commute H V
  h_ne : ∀ z, H z ≠ z
  v_ne : ∀ z, V z ≠ z
  m_ne : ∀ z, M z ≠ z
  hv_ne : ∀ z, H z ≠ V z
  mh_ne : ∀ z, M z ≠ H z
  mv_ne : ∀ z, M z ≠ V z
  adj_iff : ∀ x y, e x y = true ↔ y = H x ∨ y = V x ∨ y = M x

variable {α : Type} {e : α → α → Bool}

theorem SquareSystem.sym (g : SquareSystem e) (x y : α) (h : e x y = true) : e y x = true := by
  rcases (g.adj_iff _ _).mp h with rfl|rfl|rfl
  · exact (g.adj_iff _ _).mpr (.inl (g.involH x).symm)
  · exact (g.adj_iff _ _).mpr (.inr (.inl (g.involV x).symm))
  · exact (g.adj_iff _ _).mpr (.inr (.inr (g.involM x).symm))

theorem SquareSystem.around (g : SquareSystem e) (z : α) :
    ∃ a b y, z≠a ∧ z≠b ∧ a≠b ∧
    e z a = true ∧ e z b = true ∧
    g.M z ≠ a ∧ g.M z ≠ b ∧ g.M y ≠ a ∧ g.M y ≠ b ∧
    (∀ k, e a k = true → k=z ∨ k=y ∨ k=g.M a) ∧
    (∀ k, e b k = true → k=z ∨ k=y ∨ k=g.M b) := by
  refine ⟨g.H z,g.V z,g.H (g.V z),(g.h_ne _).symm,(g.v_ne _).symm,g.hv_ne _,
    (g.adj_iff _ _).mpr (.inl rfl),(g.adj_iff _ _).mpr (.inr (.inl rfl)),
    g.mh_ne _,g.mv_ne _,?_,?_,?_,?_⟩
  · have h := g.mv_ne (g.H (g.V z))
    rwa [←g.comm (g.V z),g.involV z] at h
  · have h := g.mh_ne (g.H (g.V z))
    rwa [g.involH (g.V z)] at h
  · intro k h; simpa only [g.involH z,←g.comm z] using (g.adj_iff _ _).mp h
  · intro k h; simpa only [g.involV z,or_left_comm,or_comm,or_assoc] using (g.adj_iff _ _).mp h

theorem tailReach {p q r : List α} (h : Reach e p q) (k : Reach e q r) : Reach e p r := by
  induction k with
  | start => exact h
  | right _ mv ih => exact .right ih mv
  | left _ mv ih => exact .left ih mv

end CubicTrap.Alternating
