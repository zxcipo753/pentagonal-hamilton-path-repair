import RotationCount

/-! Each pair of rotations crosses one complete two-level slice. -/
namespace CubicTrap.Alternating
open Posa CubicTrap.TwoExchange

private def Peels {α : Type} (e : α → α → Bool) (B : List α) (z y : α) : Prop :=
  ∃ (a x b : α) (u v : List α), B = [a] ++ u ++ [x,y] ++ v ++ [b] ∧
    e z x = true ∧ e a b = true

private theorem at_pivot {α : Type} {e : α → α → Bool} (pre tail : List α) (x z : α)
    (last : (pre ++ x :: tail).getLast? = some z) (h : e z x = true) :
    pre ++ x :: tail.reverse ∈ rightMoves e (pre ++ x :: tail) := by
  rw [rightMoves,last]
  exact turnsFrom_iff.mpr ⟨pre,x,tail,rfl,h,rfl⟩

private theorem peel {α : Type} {e : α → α → Bool} {B z y}
    (h : Peels e B z y) (S : List α) :
    ∃ M, Rotations e 2 (B ++ S ++ [z]) (S ++ M ++ [y]) := by
  obtain ⟨a,x,b,u,v,rfl,hx,hb⟩ := h
  let pref := [a] ++ u
  let tail := [y] ++ v ++ [b] ++ S ++ [z]
  have first : pref ++ x :: tail.reverse ∈ rightMoves e (pref ++ x :: tail) :=
    at_pivot pref tail x z (by
      have eq : pref ++ x :: tail = (pref ++ [x,y] ++ v ++ [b] ++ S) ++ [z] := by
        simp [tail,List.append_assoc]
      rw [eq,List.getLast?_concat]) hx
  let r := pref ++ x :: tail.reverse
  have t₁ : Rotations e 1 (pref ++ x :: tail) r := .right .start first
  let tail' := S ++ [z,x] ++ pref.reverse
  have move := at_pivot ([y] ++ v) tail' b a (e := e) (by
    have hlast : pref.reverse.getLast? = some a := by simp [pref]
    have eq : ([y] ++ v) ++ b :: tail' = (([y] ++ v) ++ [b] ++ S ++ [z,x]) ++ pref.reverse := by
      simp [tail',List.append_assoc]
    rw [eq,List.getLast?_append,hlast]; rfl) hb
  have mv : (([y] ++ v) ++ b :: tail'.reverse) ∈ rightMoves e r.reverse := by
    simpa [r,pref,tail,tail',List.append_assoc] using move
  have t₂ := Rotations.left t₁ mv
  refine ⟨[z,x] ++ pref.reverse ++ [b] ++ v.reverse,?_⟩
  simpa [pref,tail,tail',List.append_assoc] using t₂

private theorem peel_map {α β : Type} {e : α → α → Bool} {e' : β → β → Bool}
    (f : α → β) (hom : ∀ x y, e x y = true → e' (f x) (f y) = true)
    {B z y} (h : Peels e B z y) : Peels e' (B.map f) (f z) (f y) := by
  obtain ⟨a,x,b,u,v,rfl,hx,hb⟩ := h
  exact ⟨f a,f x,f b,u.map f,v.map f,by simp,hom _ _ hx,hom _ _ hb⟩

private def standard (x : V 0) : V 0 := ((show ℤ from -1-height x),A x.2)
private def brickWord := (bridge 1).map standard
private def firstBand := brickWord.take 12
private def secondBand := (brickWord.drop 12).take 12
private def thirdBand := brickWord.drop 24

private theorem one : Peels adj firstBand ((-1,2) : V 0) ((1,0) : V 0) := by
  refine ⟨firstBand[0]!,firstBand[1]!,firstBand[11]!,[],(firstBand.drop 3).take 8,?_,?_,?_⟩ <;> decide
private theorem two : Peels adj secondBand ((1,0) : V 0) ((3,5) : V 0) := by
  refine ⟨secondBand[0]!,secondBand[9]!,secondBand[11]!,(secondBand.drop 1).take 8,[],?_,?_,?_⟩ <;> decide
private theorem three : Peels adj thirdBand ((3,5) : V 0) ((5,2) : V 0) := by
  refine ⟨thirdBand[0]!,thirdBand[5]!,thirdBand[11]!,(thirdBand.drop 1).take 4,
    (thirdBand.drop 7).take 4,?_,?_,?_⟩ <;> decide

private def rise {m : ℕ} (h : ZMod m) (x : V 0) : V m :=
  (h + ((height x : ℤ) : ZMod m),x.2)

private theorem rise_hom {m : ℕ} (h : ZMod m) (x y : V 0) (e : adj x y = true) :
    adj (rise h x) (rise h y) = true := by
  rcases adj_iff.mp e with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl rfl)
  · apply adj_iff.mpr; right; left
    apply Prod.ext
    · change h + (((height x+1 : ℤ) : ZMod m)) = h + (height x : ZMod m) + 1
      push_cast; ring
    · rfl
  · apply adj_iff.mpr; right; right
    apply Prod.ext
    · change h + (((height x-1 : ℤ) : ZMod m)) = h + (height x : ZMod m) - 1
      push_cast; ring
    · rfl

private def front {m : ℕ} (h : ZMod m) (t : ℕ) :=
  ((bridge t).map standard).map (rise h)

private theorem front_step {m : ℕ} (h : ZMod m) (t : ℕ) :
    front h (t+1) = (firstBand.map (rise h)) ++ (secondBand.map (rise h)) ++
      (thirdBand.map (rise h)) ++ front (h+6) t := by
  let lower (x : V 0) : V 0 := ((show ℤ from height x-6),x.2)
  have hh : bridge (t+1) = bridge 1 ++ (bridge t).map lower := by
    change _ ++ (bridge t).map _ = (_ ++ []) ++ (bridge t).map lower
    rw [List.append_nil]; rfl
  have bands : firstBand ++ secondBand ++ thirdBand = brickWord := by decide
  simp only [front,hh,List.map_append]
  rw [show (bridge 1).map standard = brickWord from rfl, ← bands,List.map_append,List.map_append]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x _
  apply Prod.ext
  · change h + (((-1-(height x-6) : ℤ) : ZMod m)) =
      (h+6) + (((-1-height x : ℤ) : ZMod m))
    push_cast; ring
  · rfl

private theorem walk_front {m : ℕ} (t : ℕ) (h : ZMod m) (S M : List (V m)) :
    ∃ M', Rotations adj (6*t)
      (front h t ++ S ++ M ++ [(h-1,2)]) (S ++ M') := by
  induction t generalizing h M with
  | zero =>
    exact ⟨M ++ [(h-1,2)],by simpa [front,bridge,List.append_assoc] using
      (Rotations.start (e := @adj m) (p := S ++ (M ++ [(h-1,2)])))⟩
  | succ t ih =>
    let b₁ := firstBand.map (rise h)
    let b₂ := secondBand.map (rise h)
    let b₃ := thirdBand.map (rise h)
    let K := front (h+6) t ++ S ++ M
    obtain ⟨m₁,hm₁⟩ := peel (peel_map (rise h) (rise_hom h) one) (b₂ ++ b₃ ++ K)
    obtain ⟨m₂,hm₂⟩ := peel (peel_map (rise h) (rise_hom h) two) (b₃ ++ K ++ m₁)
    obtain ⟨m₃,hm₃⟩ := peel (peel_map (rise h) (rise_hom h) three) (K ++ m₁ ++ m₂)
    have entry : rise h ((-1,2) : V 0) = (h-1,2) := by
      apply Prod.ext
      · change h + ((-1 : ℤ) : ZMod m) = h-1
        push_cast; ring
      · rfl
    have h₁₂ : Rotations adj 4 ((b₁ ++ b₂ ++ b₃ ++ K) ++ [(h-1,2)])
        (((b₃ ++ K ++ m₁) ++ m₂) ++ [rise h ((3,5) : V 0)]) := by
      apply Rotations.trans (n := 2) (m := 2)
      · simpa only [b₁,entry,List.append_assoc] using hm₁
      · simpa [b₂,List.append_assoc] using hm₂
    have h₁₂₃ : Rotations adj 6 ((b₁ ++ b₂ ++ b₃ ++ K) ++ [(h-1,2)])
        ((K ++ m₁ ++ m₂ ++ m₃) ++ [((h+6)-1,2)]) := by
      apply Rotations.trans (n := 4) (m := 2) h₁₂
      have he : rise h ((5,2) : V 0) = ((h+6)-1,2) := by
        apply Prod.ext
        · change h + ((5 : ℤ) : ZMod m) = h+6-1; push_cast; ring
        · rfl
      simpa [b₃,he,List.append_assoc] using hm₃
    obtain ⟨res,hr⟩ := ih (h+6) (M ++ m₁ ++ m₂ ++ m₃)
    refine ⟨res,?_⟩
    rw [show 6*(t+1)=6+6*t by omega]
    apply Rotations.trans (n := 6) (m := 6*t)
    · simpa [b₁,b₂,b₃,K,front_step,List.append_assoc] using h₁₂₃
    · simpa [K,List.append_assoc] using hr

/-- A complete pass through the reflected half-corridor consumes exactly six
rotations for each six-level brick and exposes the beginning of the core. -/
theorem propagate (t : ℕ) (S M : List (V (modulus t))) :
    ∃ M', Rotations adj (6*t)
      ((((bridge t).map (twist t)).map (reduce (modulus t))) ++ S ++ M ++ [(19,2)])
      (S ++ M') := by
  have he : ((bridge t).map (twist t)).map (reduce (modulus t)) =
      front (20 : ZMod (modulus t)) t := by
    simp only [front,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    apply Prod.ext
    · change (((-12*(t:ℤ)-7-height x : ℤ) : ZMod (modulus t))) =
        20 + (((-1-height x : ℤ) : ZMod (modulus t)))
      have hm : ((12*(t:ℕ)+26 : ℕ) : ZMod (modulus t)) = 0 := ZMod.natCast_self _
      push_cast at hm ⊢
      linear_combination -hm
    · rfl
  rw [he]
  have e : (20:ZMod (modulus t))-1=19 := by ring
  simpa only [e] using walk_front t (20 : ZMod (modulus t)) S M

end CubicTrap.Alternating
