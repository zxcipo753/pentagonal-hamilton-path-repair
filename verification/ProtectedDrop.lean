import GateEquivalence
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves
open private gate_turn from GateRepair
variable {p : ℕ}

/-- One legal elementary move at either end, in the same orientation as the
input ordering. -/
def EndTurn {α : Type} (e : α → α → Bool) (P Q : List α) : Prop :=
  Q∈rightMoves e P ∨ Q.reverse∈rightMoves e P.reverse

/-- A finite sequence of endpoint rotations, each resulting ordering
satisfying the stated guard. The starting guard is supplied separately. -/
abbrev GuardedTurns {α : Type} (e : α → α → Bool) (W : List α → Prop) :=
  Relation.ReflTransGen (fun P Q => EndTurn e P Q ∧ W Q)

theorem GuardedTurns.reach {α : Type} {e : α → α → Bool} {W : List α → Prop} {P Q : List α}
    (run : GuardedTurns e W P Q) : Reach e P Q := by
  induction run with
  | refl => exact .start
  | tail _ step ih =>
    rcases step.1 with mv|mv
    · exact .right ih mv
    · simpa using Reach.left ih mv

private theorem last_guard {α : Type} {e : α → α → Bool} {W : List α → Prop} {P Q : List α}
    (start : W P) (run : GuardedTurns e W P Q) : W Q := by
  cases run with
  | refl => exact start
  | tail _ step => exact step.2

private theorem relax_guard {α : Type} {e : α → α → Bool} {K W : List α → Prop}
    {P Q : List α} (sub : ∀ A,K A → W A) (run : GuardedTurns e K P Q) :
    GuardedTurns e W P Q := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨step.1,sub _ step.2⟩

private theorem first_exit {α : Type} {e : α → α → Bool} {K W : List α → Prop}
    {P Q : List α} (start : W P) (run : GuardedTurns e K P Q) (gone : ¬W Q) :
    ∃ A B, GuardedTurns e (fun T => K T ∧ W T) P A ∧ W A ∧ EndTurn e A B ∧ K B ∧ ¬W B := by
  suffices (W Q ∧ GuardedTurns e (fun T => K T ∧ W T) P Q) ∨
      (∃ A B, GuardedTurns e (fun T => K T ∧ W T) P A ∧ W A ∧ EndTurn e A B ∧ K B ∧ ¬W B) by
    exact this.resolve_left (fun h => gone h.1)
  clear gone
  induction run with
  | refl => exact .inl ⟨start,.refl⟩
  | @tail A B _ step ih =>
    rcases ih with ⟨good,trace⟩|h
    · by_cases stays : W B
      · exact .inl ⟨stays,trace.tail ⟨step.1,step.2,stays⟩⟩
      · exact .inr ⟨A,B,trace,good,step.1,step.2,stays⟩
    · exact .inr h

def AvoidMatches (r : ZMod p) (forbid : Vertex p→Prop) (P : List (Vertex p)) : Prop :=
  ∀v,forbid v → ¬Uses P v (mate r v)

/-- Prefixes ending immediately before the first deletion. -/
abbrev BeforeDrop (r : ZMod p) (forbid : Vertex p→Prop) (b : Vertex p) (P : List (Vertex p)) : Prop :=
  AvoidMatches r forbid P ∧ Uses P b (mate r b)

private theorem actual_gate {r : ZMod p} {b : Vertex p} {P : List (Vertex p)} (nd : P.Nodup)
    (gate : FarGate r b P) :
    ∃Q, EndTurn (adj r) P Q ∧ ¬Uses Q b (mate r b) ∧
      ∀v : Vertex p, ¬Uses P v (mate r v) → ¬Uses Q v (mate r v) := by
  rcases gate with right|left
  · obtain ⟨Q,mv,miss,keep⟩ := gate_turn nd right
    exact ⟨Q,.inl mv,miss,keep⟩
  · obtain ⟨Q,mv,miss,keep⟩ := gate_turn (List.nodup_reverse.mpr nd) left
    refine ⟨Q.reverse,.inr (by simpa using mv),by simpa only [Uses,reverse_edges] using miss,?_⟩
    intro v no
    simpa only [Uses,reverse_edges] using keep v (by simpa only [Uses,reverse_edges] using no)

private theorem both_gate {r : ZMod p} {b : Vertex p} {P : List (Vertex p)} (nd : P.Nodup)
    (gate : FarGate r b P ∨ FarGate r (mate r b) P) :
    ∃Q, EndTurn (adj r) P Q ∧ ¬Uses Q b (mate r b) ∧
      ∀v : Vertex p, ¬Uses P v (mate r v) → ¬Uses Q v (mate r v) := by
  rcases gate with hi|ho
  · exact actual_gate nd hi
  · obtain ⟨Q,mv,miss,keep⟩ := actual_gate nd ho
    rw [show mate r (mate r b)=b from (frame r).invol _] at miss
    exact ⟨Q,mv,fun had => miss (uses_symm had),keep⟩

/-- The reachable first deletion of a distinguished matching edge, while
arbitrarily many designated matching edges remain unused at every step, is
equivalent to reaching one of its two oriented tests while it is still used. -/
theorem first_drop_gate_iff (r : ZMod p) (forbid : Vertex p→Prop) (b : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (safe : AvoidMatches r forbid P) (used : Uses P b (mate r b)) :
    (∃Q, GuardedTurns (adj r) (AvoidMatches r forbid) P Q ∧ ¬Uses Q b (mate r b)) ↔
    ∃A, GuardedTurns (adj r) (BeforeDrop r forbid b) P A ∧ (FarGate r b A ∨ FarGate r (mate r b) A) := by
  constructor
  · rintro ⟨Q,trace,gone⟩
    obtain ⟨A,B,pathTo,old,step,_,miss⟩ := first_exit (W:=fun T => Uses T b (mate r b)) used trace gone
    have cand : CanDrop r b A := by
      rcases step with mv|mv
      · exact .inl ⟨B,mv,miss⟩
      · exact .inr ⟨B.reverse,mv,by simpa only [Uses,reverse_edges] using miss⟩
    exact ⟨A,pathTo,(unrestricted_drop_iff ((reach_perm (GuardedTurns.reach pathTo)).nodup_iff.mpr nd) old).mp cand⟩
  · rintro ⟨A,pathTo,gate⟩
    obtain ⟨Q,step,miss,keep⟩ := both_gate ((reach_perm (GuardedTurns.reach pathTo)).nodup_iff.mpr nd) gate
    have before := last_guard (show BeforeDrop r forbid b P from ⟨safe,used⟩) pathTo
    have past := relax_guard (W:=AvoidMatches r forbid) (fun T (h : BeforeDrop r forbid b T) => h.1) pathTo
    exact ⟨Q,past.tail ⟨step,fun v hv => keep v (before.1 v hv)⟩,miss⟩

/-- When the other far colour f is globally avoided through the trajectory,
the whole finite sequence may be tested using just the outside pivot. -/
theorem clean_first_drop_iff (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (safe : AvoidMatches r (fun v => v.2=f) P)
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    (∃Q, GuardedTurns (adj r) (AvoidMatches r (fun v => v.2=f)) P Q ∧
      ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g))) ↔
    ∃A, GuardedTurns (adj r) (BeforeDrop r (fun v => v.2=f) (partnerPort r h g)) P A ∧
      FarGate r (partnerPort r h g) A := by
  rw [first_drop_gate_iff r _ _ nd safe used]
  constructor
  · rintro ⟨A,pathTo,gate⟩
    have pre := GuardedTurns.reach pathTo
    have perm := reach_perm pre
    have start : BeforeDrop r (fun v => v.2=f) (partnerPort r h g) P := ⟨safe,used⟩
    obtain ⟨ab,old⟩ := last_guard start pathTo
    have ndA := perm.nodup_iff.mpr nd
    exact ⟨A,pathTo,(clean_drop_iff_gate r h far ndA (reach_path (frame r).symm lg pre)
      (fun v => perm.mem_iff.trans (sup v)) ab old).mp ((unrestricted_drop_iff ndA old).mpr gate)⟩
  · rintro ⟨A,pathTo,gate⟩
    exact ⟨A,pathTo,.inl gate⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.first_drop_gate_iff
#print axioms CubicTrap.HaarPentagon.clean_first_drop_iff
