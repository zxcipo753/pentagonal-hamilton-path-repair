import TrappedExits
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes
open private CubicTrap.PentagonFactor.StrandRoutes.all_pivot CubicTrap.PentagonFactor.StrandRoutes.tail_pivot from StrandRoutes
variable {α ι : Type} {e : α → α → Bool}

private abbrev base : Choice := (false,false,false)
private def whole (s : Choice) : Choice := (!s.1,!s.2.2,!s.2.1)
private def tail (s : Choice) : Choice := (s.1,s.2.1,!s.2.2)
private def ps (i j : Pair) (s : Choice) := order Prod.swap s i j

/-- An ordinary suffix rotation may reverse the last excursion, or reverse
the whole suffix after the prefix. Here an intermediate choice is tested
for the actual rim chord required by that move. -/
private def walks (k : Port) (i j : Pair) : Nat → Choice → Choice → Bool
  | 0,s,t => s==t
  | n+1,s,t => s==t || (near (ps i j s).2.2 k && walks k i j n (whole s) t) ||
    (near (ps i j s).2.2 (ps i j s).1.2 && walks k i j n (tail s) t)

private def changed {m : α→α} (B : Rim e m) (A : List α) (I J : Strand α) (s : Choice) :=
  let u := order Strand.flip s I J
  path B A u.1 u.2

private theorem next_whole (I J : Strand α) (s : Choice) :
    let u := order Strand.flip s I J
    order Strand.flip (whole s) I J=(u.2.flip,u.1.flip) := by
  obtain ⟨o,f,b⟩ := s
  cases o <;> cases f <;> cases b <;> simp [whole,order,Strand.flip,List.reverse_reverse]

private theorem next_tail (I J : Strand α) (s : Choice) :
    let u := order Strand.flip s I J
    order Strand.flip (tail s) I J=(u.1,u.2.flip) := by
  obtain ⟨o,f,b⟩ := s
  cases o <;> cases f <;> cases b <;> simp [tail,order,Strand.flip,List.reverse_reverse]

private theorem layouts (I J : Strand α) (s : Choice) :
    let u := order Strand.flip s I J
    (u.1.pair,u.2.pair)=ps I.pair J.pair s := by
  obtain ⟨o,f,b⟩ := s
  cases o <;> cases f <;> cases b <;> rfl

private theorem walk_sound (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    (k : Port) (ha : A.getLast?=some (B.f k)) (t : Choice) (n : Nat) (s : Choice)
    (leg : EdgeChain e (changed B A I J s)) (ok : walks k I.pair J.pair n s t=true) :
    ∃ l≤n, QuietSteps g l (changed B A I J s) (changed B A I J t) := by
  induction n generalizing s with
  | zero =>
    have eqv : s=t := by simpa [walks] using ok
    exact ⟨0,le_rfl,eqv ▸ .nil _⟩
  | succ n ih =>
    let u := order Strand.flip s I J
    let o : Order := ⟨k,u.1.pair.1,u.1.pair.2,u.2.pair.1,u.2.pair.2⟩
    have orig : changed B A I J s=o.path B A u.1.inside u.2.inside := rfl
    have shape := layouts I J s
    change (u.1.pair,u.2.pair)=_ at shape
    have extend {v : Choice} (legMove : changed B A I J v∈rightMoves e (changed B A I J s))
        (same : matchingEdges g.mate (changed B A I J s)=matchingEdges g.mate (changed B A I J v))
        (next : walks k I.pair J.pair n v t=true) :
        ∃l≤n+1, QuietSteps g l (changed B A I J s) (changed B A I J t) := by
      obtain ⟨l,small,more⟩ := ih v (reach_path g.symm leg (.right .start legMove)) next
      exact ⟨l+1,by omega,.cons legMove same more⟩
    simp only [walks,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with (rfl|⟨edge,go⟩)|⟨edge,go⟩
    · exact ⟨0,Nat.zero_le _,.nil _⟩
    · rw [←shape] at edge
      have pv := CubicTrap.PentagonFactor.StrandRoutes.all_pivot (s:=o) B A u.1.inside u.2.inside ha edge
      have eqv : changed B A I J (whole s)=o.allTurn.path B A u.2.inside.reverse u.1.inside.reverse := by
        unfold changed
        rw [next_whole]
        rfl
      have bal := matchCount_neutral g.mate g.invol pv.balance (B.external o.k o.z) (B.external o.k o.a)
      apply extend (v:=whole s) _ _ go
      · simpa only [orig,eqv] using pv.move
      · rw [orig,eqv]
        exact (neutral_right g (orig ▸ leg) pv.move bal.symm).1
    · rw [←shape] at edge
      have pv := CubicTrap.PentagonFactor.StrandRoutes.tail_pivot (s:=o) B A u.1.inside u.2.inside edge
      have eqv : changed B A I J (tail s)=o.tailTurn.path B A u.1.inside u.2.inside.reverse := by
        unfold changed
        rw [next_tail]
        rfl
      have bal := matchCount_neutral g.mate g.invol pv.balance (B.external o.b o.z) (B.external o.b o.c)
      apply extend (v:=tail s) _ _ go
      · simpa only [orig,eqv] using pv.move
      · rw [orig,eqv]
        exact (neutral_right g (orig ▸ leg) pv.move bal.symm).1

private theorem catalogue : ∀ k a b c z : Port, let I : Pair := (a,b); let J : Pair := (c,z)
    [k,a,b,c,z].Nodup → legal k I J=true →
    ∀t : Choice, legal k (ps I J t).1 (ps I J t).2=true →
    walks k I J 3 base t=true ∨ (pairedNeighbours k I J=true ∧ t=(false,true,true)) := by
  set_option maxRecDepth 18000 in
  set_option maxHeartbeats 10000000 in
  decide +kernel

/-- Except for simultaneously reversing both excursions in the pairing
of the two neighbours of k, every legal local rejoining gives exactly
the same ordered path as at most three matching-preserving rotations.
The fixed root and every initially absent matching edge are preserved. -/
theorem simulate_rim_rejoining (g : Frame α ι e) (B : Rim e g.mate) (A : List α) (I J : Strand α)
    {k : Port} (head : A.getLast?=some (B.f k)) (lg : EdgeChain e (path B A I J))
    (uniq : [k,I.pair.1,I.pair.2,J.pair.1,J.pair.2].Nodup) (old : legal k I.pair J.pair=true)
    (t : Choice) (joins : let u := order Prod.swap t I.pair J.pair; legal k u.1 u.2=true) :
    let v := order Strand.flip t I J
    (∃ l≤3, QuietSteps g l (path B A I J) (path B A v.1 v.2)) ∨
      (pairedNeighbours k I.pair J.pair=true ∧ t=(false,true,true)) := by
  rcases catalogue k I.pair.1 I.pair.2 J.pair.1 J.pair.2 uniq old t joins with simulated|special
  · exact .inl (walk_sound g B A I J k head t 3 base lg simulated)
  · exact .inr special

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.simulate_rim_rejoining
