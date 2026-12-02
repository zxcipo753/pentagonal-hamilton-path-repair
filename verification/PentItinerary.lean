import PentTravel

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- The third list after the starting path records every subsequent ordering.
The block list records only crossings. Its bound and matching floor can thus
refer to the same concrete rotation sequence. -/
inductive TravelTrace (g : Frame α ι e) (floor : ℕ) :
    Option ι → List α → List ι → List (List α) → List α → Prop where
  | done {avoid p} : floor ≤ matchCount g.mate p → TravelTrace g floor avoid p [] [] p
  | go {avoid p r t q u blocks neutral rest} :
      List.Chain (QuietStep g) p neutral → (p::neutral).getLast? = some r →
      (∀ v ∈ p::neutral, floor ≤ matchCount g.mate v) →
      Cross g r t u → some (g.block (g.mate u)) ≠ avoid →
      TravelTrace g floor (some (g.block u)) t blocks rest q →
      TravelTrace g floor avoid p (g.block (g.mate u)::blocks) (neutral ++ t::rest) q

theorem Travel.trace {avoid p blocks q} (route : Travel g avoid p blocks q)
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true)) {floor : ℕ}
    (bound : floor ≤ matchCount g.mate p - blocks.length) :
    ∃ states, states.length ≤ 5 * blocks.length ∧ TravelTrace g floor avoid p blocks states q := by
  induction route with
  | done => exact ⟨[],by simp,.done (by simpa using bound)⟩
  | @go avoid p r t q u blocks quiet cross forward rest ih =>
    obtain ⟨segment,short,chain,last,all⟩ := quiet.short_states nd legal
    have init : matchCount g.mate p = matchCount g.mate r := by
      simpa only [matching_card] using congrArg Multiset.card quiet.signature
    have score := cross.score
    have reachable := Rooted.reach (quiet.root.tail cross.move)
    simp only [List.length_cons] at bound
    have next : floor ≤ matchCount g.mate t - blocks.length := by omega
    obtain ⟨states,cost,trace⟩ := ih ((reach_perm reachable).nodup_iff.mpr nd)
      (reach_path g.symm legal reachable) next
    refine ⟨segment ++ t::states,by simp only [List.length_append,List.length_cons]; omega,
      .go chain last ?_ cross forward trace⟩
    intro v hv
    have same : matchCount g.mate p = matchCount g.mate v := by
      simpa only [matching_card] using congrArg Multiset.card (all v hv).signature
    omega

/-- A single list of actual orderings simultaneously certifies the prescribed
crossings, nonbacktracking, the rotation budget, and the score floor. -/
theorem grow_or_travel_trace (g : Frame α ι e) (simple : g.simplePorts)
    (d : ℕ) (avoid : Option ι) {p : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z)
    (size : 2 ≤ p.length) :
    GrowthWithin g p d ∨ ∃ blocks states q, blocks.length=d ∧ states.length ≤ 5*d ∧
      TravelTrace g (matchCount g.mate p-d) avoid p blocks states q := by
  rcases grow_or_travel g simple d avoid nd legal last size with growth|⟨blocks,q,eqv,route⟩
  · exact .inl growth
  · obtain ⟨states,cost,trace⟩ := route.trace nd legal (floor := matchCount g.mate p-d) (by rw [eqv])
    exact .inr ⟨blocks,states,q,eqv,by simpa [eqv] using cost,trace⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.grow_or_travel_trace
