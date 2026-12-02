import LadderLocal
import Mathlib.Data.List.Chain

namespace CubicTrap.Alternating
open Posa

variable {α : Type} {e : α → α → Bool}

/-- Keep track of the orientation of a reachable ordering while shifting its cut. -/
private def OrientedSteps (e : α → α → Bool) (n : ℕ) (p q : List α) : Prop :=
  Rotations e n p q ∨ Rotations e n p q.reverse

private theorem shift_cut_steps {n : ℕ} {seed : List α} (a : α) (tail : List α) {z : α}
    (hz : (a :: tail).getLast? = some z) (closing : e z a = true)
    (h : OrientedSteps e n seed (a :: tail)) :
    OrientedSteps e (n+1) seed (tail ++ [a]) := by
  have m : a :: tail.reverse ∈ rightMoves e (a :: tail) := by
    rw [rightMoves, hz]
    exact turnsFrom_iff.mpr ⟨[], a, tail, rfl, closing, rfl⟩
  rcases h with h | h
  · exact .inr (by simpa using Rotations.right h m)
  · have m' : a :: tail.reverse ∈ rightMoves e (a :: tail).reverse.reverse := by simpa
    exact .inl (by simpa using Rotations.left h m')

private theorem walk_to_steps {seed : List α} (x : α) (l r : List α) (n : ℕ)
    (legal : (l ++ [x]).Chain' (fun u v => e u v = true))
    (closed : ∀ a ∈ (l ++ x :: r).head?, ∀ b ∈ (l ++ x :: r).getLast?, e b a = true)
    (reach : OrientedSteps e n seed (l ++ x :: r)) :
    ∃ q, Rotations e (n+l.length) seed q ∧ IsEnd q x := by
  induction l generalizing r n with
  | nil =>
    rcases reach with h | h
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr (by simp)⟩
  | cons a l ih =>
    let t := l ++ x :: r
    obtain ⟨b,hb⟩ : ∃ b, (a :: t).getLast? = some b :=
      Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by simp))
    have ca : e b a = true := closed a rfl b hb
    have step := shift_cut_steps a t hb ca reach
    have step' : OrientedSteps e (n+1) seed (l ++ x :: (r ++ [a])) := by
      simpa only [t,List.append_assoc,List.cons_append] using step
    rw [show n+(a::l).length = n+1+l.length by simp; omega]
    apply ih (r ++ [a]) (n+1) legal.tail _ step'
    intro c hc d hd
    have htail : (l ++ x :: (r ++ [a])).getLast? = some a := by
      simpa only [List.append_assoc,List.cons_append] using
        (List.getLast?_concat (l := l ++ x :: r) (a := a))
    have da : d = a := Option.some.inj (hd.symm.trans htail)
    subst d
    apply (List.chain'_cons'.mp legal).1 c
    cases l <;> simpa using hc

/-- Any vertex of a path whose ends are adjacent can be exposed by two-ended
Pósa rotations. Only the forward edges of the path and its closing edge are used. -/
theorem closed_expose_bounded {p : List α} {a b x : α}
    (legal : p.Chain' (fun u v => e u v = true))
    (headp : p.head? = some a) (tailp : p.getLast? = some b)
    (closing : e b a = true) (hx : x ∈ p) :
    ∃ q n, n < p.length ∧ Rotations e n p q ∧ IsEnd q x := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have run : ∃ q, Rotations e (0+l.length) (l ++ x :: r) q ∧ IsEnd q x := by
    apply walk_to_steps x l r 0 _ _ (Or.inl Rotations.start)
    · apply (List.chain'_append.mp (show ((l ++ [x]) ++ r).Chain' _ by simpa)).1
    · intro u hu v hv
      rw [headp] at hu
      rw [tailp] at hv
      exact (Option.some.inj hu) ▸ (Option.some.inj hv) ▸ closing
  obtain ⟨q,steps,ends⟩ := run
  exact ⟨q,l.length,by simp,by simpa using steps,ends⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.closed_expose_bounded
