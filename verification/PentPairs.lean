import PentCore
import FrontSquareModel
import Mathlib.Data.Fintype.BigOperators

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- Ordered pairs of endpoint blocks realized by arbitrary two-ended rotations. -/
def Frame.endpointPairs (g : Frame α ι e) (p : List α) : Set (ι × ι) :=
  {pair | ∃ q a b, Reach e p q ∧ q.head? = some a ∧ q.getLast? = some b ∧
    g.block a = pair.1 ∧ g.block b = pair.2}

private theorem flip_rooted {p q : List α} (h : Rooted e p q) : Reach e p.reverse q.reverse := by
  induction h with
  | refl => exact .start
  | tail _ mv ih => exact .left ih (by simpa only [List.reverse_reverse] using mv)

private theorem cannot_grow_right {p q : List α} (trap : Trapped e p) (h : Reach e p q) :
    ¬ CanGrowRight e q := by
  rintro ⟨t,z,x,run,tail,fresh,adj⟩
  have inc := (trap t (tailReach h run.reach)).1 z tail x adj
  exact fresh ((reach_perm run.reach).mem_iff.mp inc)

private theorem cannot_grow_left {p q : List α} (trap : Trapped e p) (h : Reach e p q) :
    ¬ CanGrowRight e q.reverse := by
  rintro ⟨t,z,x,run,tail,fresh,adj⟩
  have reach : Reach e p t.reverse := tailReach h (by simpa only [List.reverse_reverse] using flip_rooted run)
  have close := (trap t.reverse reach).2
  rw [List.reverse_reverse] at close
  exact fresh ((reach_perm run.reach).mem_iff.mp (close z tail x adj))

/-- Any two-ended rotation trap realizes at least the square of the
quotient girth in distinct ordered endpoint-block pairs. -/
theorem trapped_pair_lower [Finite ι] (g : Frame α ι e) {p : List α}
    (simple : g.simplePorts) (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (length : 2 ≤ p.length) (trap : Trapped e p) :
    g.quotientGraph.girth ^ 2 ≤ Nat.card (g.endpointPairs p) := by
  classical
  let T := g.tipBlocks p
  let E := g.endpointPairs p
  let F (j : T) : Set ι := {i | (i,j.val) ∈ E}
  letI := Fintype.ofFinite T
  have first := extend_or_quotient_cycle g simple nd legal length
  have low : g.quotientGraph.girth ≤ Nat.card T :=
    (first.resolve_left (cannot_grow_right trap .start)).2
  have fiber (j : T) : g.quotientGraph.girth ≤ Nat.card (F j) := by
    obtain ⟨q,b,run,tail,bj⟩ := j.property
    have perm := reach_perm run.reach
    have ll := reach_path g.symm legal run.reach
    have rl := List.chain'_reverse.mpr (ll.imp (fun a b ab => g.symm a b ab))
    have next := extend_or_quotient_cycle g simple (List.nodup_reverse.mpr (perm.nodup_iff.mpr nd)) rl
      (by simpa only [List.length_reverse,perm.length_eq] using length)
    have lb := (next.resolve_left (cannot_grow_left trap run.reach)).2
    have inclusion (i : g.tipBlocks q.reverse) : i.val ∈ F j := by
      obtain ⟨s,a,walk,tip,ai⟩ := i.property
      have hs : s.head? = some b := walk.head.trans (by simpa only [List.head?_reverse] using tail)
      exact ⟨s.reverse,a,b,tailReach run.reach (by simpa only [List.reverse_reverse] using flip_rooted walk),
        by simpa only [List.head?_reverse] using tip,by simpa only [List.getLast?_reverse] using hs,ai,bj⟩
    exact lb.trans (Nat.card_le_card_of_injective (fun i => (⟨i.val,inclusion i⟩ : F j))
      (fun _ _ h => Subtype.ext (congrArg (fun v : F j => v.val) h)))
  let send (s : (j : T) × F j) : E := ⟨(s.2.val,s.1.val),s.2.property⟩
  have inj : Function.Injective send := by
    rintro ⟨j,i⟩ ⟨k,h⟩ eqv
    have he : (i.val,j.val)=(h.val,k.val) := congrArg Subtype.val eqv
    obtain rfl : j=k := Subtype.ext (congrArg Prod.snd he)
    have same : i=h := Subtype.ext (congrArg Prod.fst he)
    subst h; rfl
  calc
    g.quotientGraph.girth ^ 2 = g.quotientGraph.girth * g.quotientGraph.girth := pow_two _
    _ ≤ Nat.card T * g.quotientGraph.girth := Nat.mul_le_mul_right _ low
    _ = ∑ _ : T, g.quotientGraph.girth := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ j : T, Nat.card (F j) := Finset.sum_le_sum (fun j _ => fiber j)
    _ = Nat.card ((j : T) × F j) := Nat.card_sigma.symm
    _ ≤ Nat.card E := Nat.card_le_card_of_injective send inj

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.trapped_pair_lower
