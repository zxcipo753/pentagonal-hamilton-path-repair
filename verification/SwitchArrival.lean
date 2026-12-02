import ShieldArrival
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
variable {α ι : Type} {e : α → α → Bool}

/-- A quotient target pair, or an endpoint with a neighbour outside the path. -/
def arrivalGoal (g : Frame α ι e) (T : ι → ι → Prop) (P : List α) : Prop :=
  ∃u v, P.head?=some u ∧ P.getLast?=some v ∧
    (T (g.block u) (g.block v) ∨ ∃z, z∉P ∧ (e u z=true ∨ e v z=true))

/-- Each phase fixes the first endpoint. Reading the resulting list backwards
changes which end moves in the next phase. -/
def phaseArrival (g : Frame α ι e) (f : α) (T : ι → ι → Prop) : ℕ → List α → Prop
  | 0,P => arrivalGoal g T P
  | n+1,P => arrivalGoal g T P ∨ ∃Q, ShieldRoot g f P Q ∧ phaseArrival g f T n Q.reverse

private theorem win_now {g : Frame α ι e} {P : List α} {T : ι → ι → Prop}
    (goal : arrivalGoal g T P) (f : α) (n : ℕ) : phaseArrival g f T n P := by
  cases n with
  | zero => exact goal
  | succ n => exact .inl goal

/-- The component of b in the graph induced on S contains a cycle. -/
def inCyclicComponent (H : SimpleGraph ι) (S : Set ι) (b : ι) : Prop :=
  ∃ hb : b∈S, ∃i : S, (H.induce S).Reachable ⟨b,hb⟩ i ∧ ∃w : (H.induce S).Walk i i, w.IsCycle

/-- A quotient-only necessary condition for surviving n alternating phases.
K contains the possible nonroot blocks with four vertices in the initial support. -/
def survivesPhases (H : SimpleGraph ι) (K : Set ι) (T : ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0,i,j => ¬T i j
  | n+1,i,j => ¬T i j ∧ inCyclicComponent H {z | (z=i ∨ z∈K) ∧ survivesPhases H K T n z i} j

/-- Elimination of the initial ordered pair gives a protected sequence of
at most n rooted phases, alternating the moving end. -/
theorem alternating_arrival [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) (K : Set ι) (T : ι → ι → Prop) (n : ℕ) {P : List α} {u v : α}
    (hd : P.head?=some u) (tl : P.getLast?=some v) (nd : P.Nodup) (leg : EdgeChain e P)
    (long : 2≤P.length) (safe : ¬Uses P f (g.mate f)) (dense : ∀ b, FourIn g P b → b∈K) :
    ¬survivesPhases g.quotientGraph K T n (g.block u) (g.block v) → phaseArrival g f T n P := by
  classical
  contrapose!
  intro bad
  have avoid : ¬ T (g.block u) (g.block v) := fun hit => bad (win_now ⟨u,v,hd,tl,.inl hit⟩ f n)
  induction n generalizing P u v with
  | zero => exact avoid
  | succ n ih =>
    refine ⟨avoid,?_⟩
    have nextBad {Q : List α} (run : ShieldRoot g f P Q) : ¬phaseArrival g f T n Q.reverse :=
      fun hit => bad (.inr ⟨Q,run,hit⟩)
    have nogrow : ¬ShieldGrowth g f P := by
      rintro ⟨Q,z,w,run,last,outside,contact⟩
      have perm := reach_perm (ShieldRoot.ordinary run).reach
      have goal : arrivalGoal g T Q.reverse := ⟨z,u,by simpa using last,
        by simpa using (ShieldRoot.ordinary run).head.trans hd,
        .inr ⟨w,fun mem => outside (perm.mem_iff.mp (List.mem_reverse.mp mem)),.inl contact⟩⟩
      exact nextBad run (win_now goal f n)
    let S:=shieldBlocks g f P
    let A:= {z | (z=g.block u ∨ z∈K) ∧ survivesPhases g.quotientGraph K T n z (g.block u)}
    have incl : S⊆A := by
      intro z hz
      refine ⟨or_iff_not_imp_left.mpr (fun diff => dense z (protected_four_in_trapped_block g hd nd leg nogrow hz diff)),?_⟩
      obtain ⟨Q,w,run,last,eqv⟩ := hz
      subst z
      have root:=ShieldRoot.ordinary run
      have perm:=reach_perm root.reach
      have hdQ : Q.reverse.head?=some w := by simpa using last
      have tlQ : Q.reverse.getLast?=some u := by simpa using root.head.trans hd
      have legalQ := (List.chain'_reverse.mpr ((reach_path g.symm leg root.reach).imp (fun a b h => g.symm a b h)) : EdgeChain e Q.reverse)
      have safeQ : ¬Uses Q f (g.mate f) := by
        cases run with
        | refl => exact safe
        | tail _ step => exact step.2
      have ns := nextBad run
      have anti : ¬ T (g.block w) (g.block u) := fun hit => ns (win_now ⟨w,u,hdQ,tlQ,.inl hit⟩ f n)
      apply ih hdQ tlQ (List.nodup_reverse.mpr (perm.nodup_iff.mpr nd)) legalQ (by simpa [←perm.length_eq] using long)
        (by simpa [Uses,reverse_edges] using safeQ) _ ns anti
      intro b hb
      obtain ⟨emb,all⟩ := hb
      exact dense b ⟨emb, fun i => ⟨perm.mem_iff.mp (List.mem_reverse.mp (all i).1),(all i).2⟩⟩
    let j : S := ⟨g.block v,P,v,.refl,tl,rfl⟩
    obtain ⟨i,travel,w,loop⟩ := cycle_from_attained_block g simple f nd leg long safe nogrow j
    let map := g.quotientGraph.induceHomOfLE incl
    exact ⟨incl j.property,map i,travel.map map.toHom,w.map map.toHom,loop.map map.injective⟩

private theorem reverse_guard {g : Frame α ι e} {f : α} {P Q : List α}
    (r : GuardedTurns e (fun L => ¬Uses L f (g.mate f)) P Q) :
    GuardedTurns e (fun L => ¬Uses L f (g.mate f)) P.reverse Q.reverse := by
  induction r with
  | refl => exact .refl
  | tail _ step ih =>
    refine ih.tail ⟨?_,by simpa [Uses,reverse_edges] using step.2⟩
    rcases step.1 with mv|mv
    · exact .inr (by simpa using mv)
    · exact .inl mv

/-- Translation of a winning phase certificate back to the original orientation. -/
theorem phase_arrival_trace (g : Frame α ι e) (f : α) (T : ι → ι → Prop)
    (sym : ∀i j,T i j → T j i) (n : ℕ) {P : List α} (win : phaseArrival g f T n P) :
    ∃Q, GuardedTurns e (fun L => ¬Uses L f (g.mate f)) P Q ∧ arrivalGoal g T Q := by
  induction n generalizing P with
  | zero => exact ⟨P,.refl,win⟩
  | succ n ih =>
    rcases win with hit|⟨Q,r,win⟩
    · exact ⟨P,.refl,hit⟩
    obtain ⟨V,s,a,b,ha,hb,h⟩ := ih win
    refine ⟨V.reverse, r.guarded.trans (by simpa using reverse_guard s),b,a,by simpa using hb,by simpa using ha,?_⟩
    rcases h with t|⟨w,ext,ed⟩
    · exact .inl (sym _ _ t)
    · exact .inr ⟨w,by simpa using ext,ed.symm⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.alternating_arrival
#print axioms CubicTrap.PentagonFactor.phase_arrival_trace
