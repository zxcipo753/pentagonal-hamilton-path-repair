import Descent

/-! Reachability versions of the gluing and descent arguments in Wu and Peng,
DOI 10.5281/zenodo.24621624 (CC BY 4.0). They retain the endpoint locations. -/
namespace Posa
variable {V W : Type*}
private theorem turns_prefix (e : V → V → Bool) (z : V) (frontPart tail : List V)
    (hn : ∀ x ∈ frontPart, e z x ≠ true) :
    turnsFrom e z (frontPart ++ tail) = (turnsFrom e z tail).map (frontPart ++ ·) := by
  induction frontPart with
  | nil => simp
  | cons a as ih =>
    have ha := hn a (.head _)
    have hrest : ∀ x ∈ as, e z x ≠ true := fun x hx => hn x (.tail _ hx)
    simp [turnsFrom,ha,ih hrest,List.map_map,Function.comp_def]

private theorem last_append_right (a b : List V) (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? := by
  rcases List.eq_nil_or_concat b with h|⟨l,v,rfl⟩
  · contradiction
  · simp [List.concat_eq_append,List.append_assoc]

private theorem restrict_moves (e : V → V → Bool) (front back : List V) (hback : back ≠ [])
    (hs : Sealed e back) (dis : ∀ x ∈ front, x ∉ back) :
    rightMoves e (front ++ back) = (rightMoves e back).map (front ++ ·) := by
  simp only [rightMoves,last_append_right _ _ hback]
  split
  · simp
  next z hz => exact turns_prefix _ _ _ _ (fun x hx hex => dis x hx (hs z hz x hex))

theorem join_localize (edge : V → V → Bool) (A B : List (List V)) (mid : List V)
    (ha0 : ∀ a ∈ A, a ≠ []) (hb0 : ∀ b ∈ B, b ≠ [])
    (haClosed : ∀ a ∈ A, ∀ t ∈ rightMoves edge a, t ∈ A)
    (hbClosed : ∀ b ∈ B, ∀ t ∈ rightMoves edge b, t ∈ B)
    (haSeal : ∀ a ∈ A, Sealed edge a) (hbSeal : ∀ b ∈ B, Sealed edge b)
    (hab : ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ a, x ∉ b)
    (hma : ∀ x ∈ mid, ∀ a ∈ A, x ∉ a) (hmb : ∀ x ∈ mid, ∀ b ∈ B, x ∉ b)
    {a b : List V} (ha : a ∈ A) (hb : b ∈ B) :
    ∀ q, Reach edge (a.reverse ++ mid ++ b) q → ∃ a ∈ A, ∃ b ∈ B, q = a.reverse ++ mid ++ b := by
  intro q hq
  induction hq with
  | start => exact ⟨a,ha,b,hb,rfl⟩
  | right _ ht ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    rw [restrict_moves edge _ _ (hb0 _ hb) (hbSeal _ hb)] at ht
    · obtain ⟨b',hb',rfl⟩ := List.mem_map.mp ht
      exact ⟨a,ha,b',hbClosed _ hb _ hb',rfl⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hab _ ha _ hb _ (List.mem_reverse.mp hx)
      · exact hmb _ hx _ hb
  | left _ ht ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    rw [show (a.reverse ++ mid ++ b).reverse = (b.reverse ++ mid.reverse) ++ a by simp] at ht
    rw [restrict_moves edge _ _ (ha0 _ ha) (haSeal _ ha)] at ht
    · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ht
      exact ⟨a',haClosed _ ha _ ha',b,hb,by simp⟩
    · intro x hx hxa
      rcases List.mem_append.mp hx with hx|hx
      · exact hab _ ha _ hb x hxa (List.mem_reverse.mp hx)
      · exact hma _ (List.mem_reverse.mp hx) _ ha hxa
theorem lift_reachable (e : V → V → Bool) (e' : W → W → Bool) (f : V → W)
    (p : List V) (trap : Trapped e p)
    (inj : ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y)
    (hom : ∀ x y, e x y = true → e' (f x) (f y) = true)
    (onto : ∀ x y', e' (f x) y' = true → ∃ y, e x y = true ∧ f y = y') :
    ∀ q, Reach e' (p.map f) q → ∃ s, Reach e p s ∧ s.map f = q := by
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
end Posa
