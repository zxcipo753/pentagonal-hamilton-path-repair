import Descent
import Mathlib.Data.List.Chain

namespace PosaExchange
open Posa
variable {α : Type} {e : α → α → Bool}
private abbrev Legal (e : α → α → Bool) (p : List α) :=
  p.Chain' (fun x y => e x y = true)

private theorem legal_rev (sym : ∀ x y, e x y = true → e y x = true)
    {p : List α} (h : Legal e p) : Legal e p.reverse := by
  rw [Legal,List.chain'_reverse]
  exact h.imp (fun x y h => sym x y h)

private theorem legal_turn (sym : ∀ x y, e x y = true → e y x = true)
    {p q : List α} (hp : Legal e p) (hq : q ∈ rightMoves e p) : Legal e q := by
  unfold rightMoves at hq
  split at hq
  · simp_all
  next z hz =>
    obtain ⟨l,x,r,rfl,had,rfl⟩ := turnsFrom_iff.mp hq
    rcases List.eq_nil_or_concat r with rfl|⟨rest,b,rfl⟩
    · simpa using hp
    simp [List.concat_eq_append] at hz
    change ((x :: rest) ++ [b]).getLast? = some z at hz
    have hend := List.getLast?_append_of_ne_nil (x :: rest) (show [b] ≠ [] by simp)
    have heq : b=z := Option.some.inj (hend.symm.trans hz)
    subst z
    let u := l ++ [x]
    simp only [List.concat_eq_append] at hp ⊢
    have hsplit : Legal e (u ++ (rest ++ [b])) := by simpa [u] using hp
    rw [Legal,List.chain'_append] at hsplit
    have hh : Legal e (u ++ (rest ++ [b]).reverse) := by
      rw [Legal,List.chain'_append]
      refine ⟨hsplit.1,legal_rev sym hsplit.2.1,?_⟩
      intro a ha c hc
      have ax : a=x := by simpa [u,eq_comm] using ha
      have cb : c=b := by simpa [eq_comm] using hc
      simpa [ax,cb] using sym _ _ had
    simpa [u] using hh

theorem reach_path (sym : ∀ x y, e x y = true → e y x = true)
    {p q : List α} (hp : p.Chain' (fun x y => e x y = true))
    (h : Reach e p q) : q.Chain' (fun x y => e x y = true) := by
  induction h with
  | start => exact hp
  | right _ h ih => exact legal_turn sym ih h
  | left _ h ih => exact legal_rev sym (legal_turn sym (legal_rev sym ih) h)

end PosaExchange
