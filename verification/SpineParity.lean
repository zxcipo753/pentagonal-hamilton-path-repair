import OccupiedSpine

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
variable {α ι : Type} {e : α → α → Bool}

/-- In a bipartite quotient, the parity of the number of crossings in a
physical order is determined by the shores of its first and last blocks. -/
theorem crossing_parity [DecidableEq ι] (g : Frame α ι e) (shore : ι → Bool)
    (flip : ∀v,shore (g.block (g.mate v))= !(shore (g.block v)))
    (x : α) (xs : List α) {z : α} (last : (x::xs).getLast?=some z) (law : EdgeChain e (x::xs)) :
    (changes g x xs).length%2 = if shore (g.block x)=shore (g.block z) then 0 else 1 := by
  induction xs generalizing x with
  | nil =>
    have eqv : x=z := by simpa using last
    simp [changes,eqv]
  | cons y ys ih =>
    have next := ih y (by simpa only [List.getLast?_cons_cons] using last) (List.chain'_cons.mp law).2
    by_cases same : g.block x=g.block y
    · simpa only [changes,if_pos same,same] using next
    · have step := ((g.adj x y).mp (List.chain'_cons.mp law).1).resolve_right (fun h=>same h.1)
      have opp : shore (g.block y)= !(shore (g.block x)) := step ▸ flip x
      simp only [changes,if_neg same,List.length_cons]
      rw [opp] at next
      generalize (changes g y ys).length = n at next ⊢
      cases sx : shore (g.block x) <;> cases sz : shore (g.block z) <;>
        simp only [sx, sz, Bool.not_true, Bool.not_false, if_true, if_false, Bool.true_eq_false, Bool.false_eq_true] at next ⊢ <;> omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.crossing_parity
