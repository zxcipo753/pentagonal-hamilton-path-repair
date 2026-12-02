import Gluing

/-! Transport of finite rotation certificates under graph coverings.
An adjacency comparison is required only within each individual path. -/
namespace Posa

variable {V W : Type*}

theorem map_turns (e : V → V → Bool) (e' : W → W → Bool) (f : V → W)
    (p : List V) (z : V) (ha : ∀ y ∈ p, e z y = e' (f z) (f y)) :
    turnsFrom e' (f z) (p.map f) = (turnsFrom e z p).map (List.map f) := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    have he := ha y (.head _)
    have htail : ∀ x ∈ ys, e z x = e' (f z) (f x) := fun x hx => ha x (.tail _ hx)
    cases h : e z y <;>
      simp [turnsFrom,← he,h,ih htail,List.map_map,List.map_reverse,Function.comp_def]

private theorem map_rightMoves (e : V → V → Bool) (e' : W → W → Bool) (f : V → W)
    (p : List V) (ha : ∀ x ∈ p, ∀ y ∈ p, e x y = e' (f x) (f y)) :
    rightMoves e' (p.map f) = (rightMoves e p).map (List.map f) := by
  simp only [rightMoves, List.getLast?_map]
  cases hz : p.getLast? with
  | none => simp
  | some z =>
    simp only [Option.map_some]
    apply map_turns
    apply ha
    exact List.mem_of_getLast? hz

theorem transport_closed (edge : V → V → Bool) (edge' : W → W → Bool)
    (f : V → W) (A : List (List V))
    (hclosed : ∀ p ∈ A, ∀ q ∈ rightMoves edge p, q ∈ A)
    (hadj : ∀ p ∈ A, ∀ x ∈ p, ∀ y ∈ p, edge x y = edge' (f x) (f y)) :
    ∀ p ∈ A.map (List.map f), ∀ q ∈ rightMoves edge' p, q ∈ A.map (List.map f) := by
  rintro p hp q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  rw [map_rightMoves _ _ _ _ (hadj t ht)] at hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact List.mem_map_of_mem (hclosed _ ht _ hs)

theorem transport_sealed (edge : V → V → Bool) (edge' : W → W → Bool)
    (f : V → W) (A : List (List V))
    (hsealed : ∀ p ∈ A, Sealed edge p)
    (hlocal : ∀ x y', edge' (f x) y' = true → ∃ y, edge x y = true ∧ f y = y') :
    ∀ p ∈ A.map (List.map f), Sealed edge' p := by
  rintro p hp z hz x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  rw [List.getLast?_map] at hz
  cases hv : t.getLast? with
  | none => simp [hv] at hz
  | some v =>
    have heq : f v = z := by simpa [hv] using (show (t.getLast?.map f) = some z from hz)
    subst z
    obtain ⟨y,hy,rfl⟩ := hlocal v x hx
    exact List.mem_map_of_mem (hsealed _ ht _ hv _ hy)

theorem transport_nonempty (f : V → W) (A : List (List V))
    (h : ∀ p ∈ A, p ≠ []) : ∀ p ∈ A.map (List.map f), p ≠ [] := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  simpa using h t ht

end Posa
