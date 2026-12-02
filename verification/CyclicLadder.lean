import LadderFrame

/-! Cyclic two-row ladders, with a parallel or crossed pair of edges between
each successive pair of columns. Zero twists give a prism. A single twist
gives the Möbius ladder, with the end of each rail joined to the other rail. -/
namespace CubicTrap.Alternating
namespace CyclicLadder

abbrev Vertex (m : ℕ) := ZMod m × Bool
variable {m : ℕ}

private def turn (s b : Bool) := if s then !b else b
private theorem turn_invol (s b : Bool) : turn s (turn s b) = b := by cases s <;> simp [turn]
private theorem turn_not (s b : Bool) : turn s (!b) = !(turn s b) := by cases s <;> simp [turn]

def rung (x : Vertex m) : Vertex m := (x.1,!x.2)
def step (σ : ZMod m → Bool) (x : Vertex m) : Vertex m := (x.1+1,turn (σ x.1) x.2)
def back (σ : ZMod m → Bool) (x : Vertex m) : Vertex m := (x.1-1,turn (σ (x.1-1)) x.2)

@[simp] private theorem rung_rung (x : Vertex m) : rung (rung x) = x := by simp [rung]
@[simp] private theorem back_step (σ : ZMod m → Bool) (x : Vertex m) : back σ (step σ x) = x := by
  simp [back,step,turn_invol]
@[simp] private theorem step_back (σ : ZMod m → Bool) (x : Vertex m) : step σ (back σ x) = x := by
  simp [back,step,turn_invol]
private theorem step_rung (σ : ZMod m → Bool) (x : Vertex m) : step σ (rung x) = rung (step σ x) := by
  simp [step,rung,turn_not]

def adj (σ : ZMod m → Bool) (x y : Vertex m) : Bool :=
  decide (y = rung x ∨ y = step σ x ∨ y = back σ x)

theorem adj_iff (σ : ZMod m → Bool) (x y : Vertex m) : adj σ x y = true ↔
    y = rung x ∨ y = step σ x ∨ y = back σ x := by simp [adj]

theorem symm (σ : ZMod m → Bool) (x y : Vertex m) (h : adj σ x y = true) : adj σ y x = true := by
  rcases (adj_iff ..).mp h with rfl|rfl|rfl <;> simp [adj]

def a (σ : ZMod m → Bool) (v : Vertex m) : ℕ → Vertex m
  | 0 => v
  | n+1 => step σ (rung (a σ v n))
def b (σ : ZMod m → Bool) (v : Vertex m) (n : ℕ) := rung (a σ v n)

@[simp] theorem a_zero (σ : ZMod m → Bool) (v : Vertex m) : a σ v 0 = v := rfl
theorem b_succ (σ : ZMod m → Bool) (v : Vertex m) (i : ℕ) :
    b σ v (i+1) = step σ (a σ v i) := by simp [b,a,step_rung]

theorem height_a (σ : ZMod m → Bool) (v : Vertex m) (i : ℕ) :
    (a σ v i).1 = v.1 + i := by
  induction i with
  | zero => simp
  | succ i ih => change (a σ v i).1+1= _; rw [ih,Nat.cast_succ,add_assoc]
theorem height_b (σ : ZMod m → Bool) (v : Vertex m) (i : ℕ) :
    (b σ v i).1 = v.1 + i := height_a σ v i

private theorem cast_ne_zero {m n : ℕ} (hn : 0<n) (hlt : n<m) : (n : ZMod m) ≠ 0 :=
  fun eq => (Nat.not_le.mpr hlt) (Nat.le_of_dvd hn ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp eq))

private theorem height_dist {v : ZMod m} (i k : ℕ) (hk : 0<k) (hlt : k<m) :
    v+i ≠ v+((i+k : ℕ) : ZMod m) := by
  have h := @cast_ne_zero m k hk hlt
  rw [Nat.cast_add,←add_assoc]
  exact fun he => h (add_left_cancel (show (v+i)+k = (v+i)+0 by simpa using he.symm))

/-- A ladder frame based at any omitted vertex, for any choice of twist
locations. The columns number m, and every other column is present. -/
theorem frame (hm : 3 ≤ m) (σ : ZMod m → Bool) (v : Vertex m) :
    LadderFrame (adj σ) (a σ v) (b σ v) (m-1) := by
  letI : NeZero m := ⟨by omega⟩
  refine ⟨symm σ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (adj_iff ..).mpr (.inl (rung_rung _).symm)
  · intro i
    exact (adj_iff ..).mpr (.inr (.inl rfl))
  · intro i
    apply symm σ
    exact (adj_iff ..).mpr (.inr (.inl (b_succ ..)))
  · refine ⟨back σ (b σ v 0),?_,?_⟩
    · intro he
      have hf := congrArg Prod.fst he
      change v.1-1=v.1+1 at hf
      have h₀ : (2 : ZMod m) ≠ 0 := @cast_ne_zero m 2 (by decide) (by omega)
      exact h₀ (by linear_combination -hf)
    · intro y hy
      rcases (adj_iff ..).mp hy with he|he|he
      · exact .inl (he.trans (rung_rung _))
      · exact .inr (.inl he)
      · exact .inr (.inr he)
  · intro i y hy
    rcases (adj_iff ..).mp hy with he|he|he
    · exact .inr (.inl (he.trans (rung_rung _)))
    · exact .inr (.inr he)
    · simpa only [b_succ,back_step] using Or.inl he
  · intro i
    constructor
    · intro he
      have hf := congrArg Prod.fst he
      simp only [height_b] at hf
      exact height_dist i 1 (by decide) (by omega) hf
    · intro he
      have hf := congrArg Prod.fst he
      simp only [height_b] at hf
      exact height_dist i 2 (by decide) (by omega) hf
  · intro i he
    have hf := congrArg Prod.fst he
    simp only [height_b,height_a] at hf
    exact height_dist (i+1) 1 (by decide) (by omega) hf.symm
  · intro i hi
    have hn := @cast_ne_zero m (i+1) (by omega) (by omega)
    constructor <;> intro he <;> have hf := congrArg Prod.fst he <;>
      simp only [height_b,height_a,Nat.cast_zero,add_zero] at hf <;>
      exact hn (add_left_cancel (show v.1+((i+1 : ℕ) : ZMod m) = v.1+0 by simpa using hf))
  · intro x
    let d := (x.1-v.1).val
    have hlt : d<m := ZMod.val_lt _
    have hc : x.1 = v.1 + (d : ZMod m) := by
      dsimp [d]
      rw [ZMod.natCast_zmod_val]
      ring
    have decomp : x = a σ v d ∨ x = b σ v d := by
      have ht : x.1 = (a σ v d).1 := hc.trans (height_a σ v d).symm
      by_cases hr : x.2 = (a σ v d).2
      · exact .inl (Prod.ext ht hr)
      · apply Or.inr
        refine Prod.ext (show x.1 = (b σ v d).1 from ht) ?_
        change x.2 = !(a σ v d).2
        cases hx : x.2 <;> cases hy : (a σ v d).2 <;> simp_all
    cases hd : d with
    | zero =>
      rw [hd] at decomp
      exact decomp.elim Or.inl (fun h => Or.inr (Or.inl h))
    | succ i => exact .inr (.inr ⟨i,by omega,hd ▸ decomp⟩)
  · intro he
    have hb := congrArg Prod.snd he
    change (!v.2) = v.2 at hb
    cases hh : v.2 <;> simp [hh] at hb
end CyclicLadder
end CubicTrap.Alternating
