import Transport

namespace Posa
variable {V W : Type*}

theorem turn_perm {e : V → V → Bool} {p q : List V} (h : q ∈ rightMoves e p) :
    q.Perm p := by
  unfold rightMoves at h
  split at h
  next => simp at h
  next z _ =>
    obtain ⟨l,x,r,rfl,_,rfl⟩ := turnsFrom_iff.mp h
    exact (r.reverse_perm.cons x).append_left l

theorem reach_perm {e : V → V → Bool} {p q : List V} (h : Reach e p q) :
    q.Perm p := by
  induction h with
  | start => exact .refl _
  | right _ h ih => exact (turn_perm h).trans ih
  | left _ h ih => exact (List.reverse_perm _).trans ((turn_perm h).trans ((List.reverse_perm _).trans ih))

/-- A locally surjective graph map descends a trap whenever it identifies no
two vertices of the seed. Edges between other vertices of the image may change. -/
theorem map_trapped (e : V → V → Bool) (e' : W → W → Bool) (f : V → W)
    (p : List V) (trap : Trapped e p)
    (inj : ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y)
    (hom : ∀ x y, e x y = true → e' (f x) (f y) = true)
    (onto : ∀ x y', e' (f x) y' = true → ∃ y, e x y = true ∧ f y = y') :
    Trapped e' (p.map f) := by
  have mapped_sealed (s : List V) (hs : Sealed e s) : Sealed e' (s.map f) :=
    transport_sealed e e' f [s] (by simpa using hs) onto _ (by simp)
  have lift_turn (s : List V) (hs : Sealed e s) (perm : s.Perm p) {q : List W}
      (ht : q ∈ rightMoves e' (s.map f)) :
      ∃ w, w ∈ rightMoves e s ∧ w.map f = q := by
    unfold rightMoves at ht ⊢
    rw [List.getLast?_map] at ht
    cases hz : s.getLast? with
    | none => simp [hz] at ht
    | some z =>
      simp only [hz,Option.map_some] at ht
      have he (x : V) (hx : x ∈ s) : e z x = e' (f z) (f x) := by
        apply Bool.eq_iff_iff.mpr
        refine ⟨hom z x, fun hh => ?_⟩
        obtain ⟨y,hy,hfy⟩ := onto z (f x) hh
        have heq := inj y (perm.mem_iff.mp (hs z hz y hy)) x (perm.mem_iff.mp hx) hfy
        exact heq ▸ hy
      change q ∈ turnsFrom e' (f z) (s.map f) at ht
      rw [map_turns e e' f s z he] at ht
      exact List.mem_map.mp ht
  intro q hr
  have hrep : ∃ s, Reach e p s ∧ s.map f = q := by
    induction hr with
    | start => exact ⟨p,.start,rfl⟩
    | right _ ht ih =>
      obtain ⟨s,hs,rfl⟩ := ih
      obtain ⟨w,hw,rfl⟩ := lift_turn _ (trap _ hs).1 (reach_perm hs) ht
      exact ⟨w,.right hs hw,rfl⟩
    | left _ ht ih =>
      obtain ⟨s,hs,rfl⟩ := ih
      rw [← List.map_reverse] at ht
      obtain ⟨w,hw,rfl⟩ := lift_turn _ (trap _ hs).2 (s.reverse_perm.trans (reach_perm hs)) ht
      exact ⟨w.reverse,.left hs hw,List.map_reverse ..⟩
  obtain ⟨s,hs,rfl⟩ := hrep
  exact ⟨mapped_sealed _ (trap _ hs).1,by rw [← List.map_reverse]; exact mapped_sealed _ (trap _ hs).2⟩
end Posa
