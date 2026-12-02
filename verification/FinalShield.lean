import GateEquivalence
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor
variable {p : ℕ}

private theorem exposes_stays_off (r : ZMod p) (h : Vertex p) {P Q : List (Vertex p)} {k : Fin 5}
    (far : k=h.2+2 ∨ k=h.2-2) (lg : P.Chain' (graph r).Adj) (missing : h∉P)
    (notYet : ¬IsEnd P (mate r h)) (mv : Q∈rightMoves (adj r) P) (hits : IsEnd Q (mate r h))
    (off : ¬Uses P (partnerPort r h k) (mate r (partnerPort r h k))) :
    ¬Uses Q (partnerPort r h k) (mate r (partnerPort r h k)) := by
  obtain ⟨same,eqv|⟨x,z,y,_,last,_,cut,balance⟩⟩ := right_change mv
  · exact eqv ▸ off
  have hit : y=mate r h := by
    rcases hits with first|finish
    · exact (notYet (.inl (same.trans first))).elim
    · exact Option.some.inj (last.symm.trans finish)
  subst y
  have incident := (moves r (mate r h) x).mp (uses_legal (frame r).symm lg (uses_symm cut))
  have rank : x.2 ≠ k := by
    rcases incident with hx|hx|hx
    · rw [(show mate r (mate r h)=h from (frame r).invol _)] at hx
      exact (missing (hx ▸ uses_mem cut)).elim
    · rw [hx]
      exact (show ∀j k:Fin 5, (k=j+2 ∨ k=j-2) → j+1≠k by decide) _ _ far
    · rw [hx]
      exact (show ∀j k:Fin 5, (k=j+2 ∨ k=j-2) → j-1≠k by decide) _ _ far
  let b := partnerPort r h k
  intro changed
  have mem : s(b,mate r b) ∈ edges P + {s(x,z)} := balance.symm ▸
    (Multiset.mem_add.mpr (.inl changed) : s(b,mate r b) ∈ edges Q + {s(x,mate r h)})
  have eqv := Multiset.mem_singleton.mp ((Multiset.mem_add.mp mem).resolve_left off)
  rcases Sym2.eq_iff.mp eqv with first|second
  · exact rank (congrArg Prod.snd first.1.symm)
  · exact rank (congrArg Prod.snd second.2.symm)

private theorem final_turn (r : ZMod p) (h : Vertex p) {P S : List (Vertex p)} {n : ℕ} {k : Fin 5}
    (far : k=h.2+2 ∨ k=h.2-2) (lg : P.Chain' (graph r).Adj) (missing : h∉P)
    (notYet : ¬IsEnd P (mate r h)) (nb : n≤1) (steps : Rotations (adj r) n P S) (hits : IsEnd S (mate r h))
    (off : ¬Uses P (partnerPort r h k) (mate r (partnerPort r h k))) :
    ¬Uses S (partnerPort r h k) (mate r (partnerPort r h k)) := by
  cases steps with
  | start => exact off
  | @right j _ A Q prior mv =>
    obtain rfl : j=0 := by omega
    cases prior
    exact exposes_stays_off r h far lg missing notYet mv hits off
  | @left j _ A Q prior mv =>
    obtain rfl : j=0 := by omega
    cases prior
    have lg' : P.reverse.Chain' (graph r).Adj := List.chain'_reverse.mpr (lg.imp fun _ _ ed => ed.symm)
    have notYet' : ¬IsEnd P.reverse (mate r h) := by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using notYet
    have hit' : IsEnd Q (mate r h) := by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using hits
    simpa only [Uses,reverse_edges] using exposes_stays_off r h far lg' (by simpa using missing)
      notYet' mv hit' (by simpa only [Uses,reverse_edges] using off)

/-- Both marked matching edges can be kept absent all the way from their
joint omission through the final exposure of the hole's matching partner. -/
theorem shielded_gate_repair (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (gate : FarGate r (partnerPort r h g) P ∨ FarGate r (mate r (partnerPort r h g)) P) :
    ∃Q, Rotations (adj r) 1 P Q ∧ ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g)) ∧
      ∃ n≤1, ∃S, Rotations (adj r) n Q S ∧ IsEnd S (mate r h) ∧
      ¬Uses S (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      ¬Uses S (partnerPort r h g) (mate r (partnerPort r h g)) := by
  obtain ⟨Q,turn,nog,nof,n,bound,S,steps,hit⟩ := local_gate_repair r h far nd lg sup shield gate
  refine ⟨Q,turn,nof,nog,?_⟩
  by_cases done : IsEnd Q (mate r h)
  · exact ⟨0,by decide,Q,.start,done,nof,nog⟩
  have leg := reach_path (frame r).symm lg turn.reach
  have missing : h∉Q := fun mem => (sup h).mp ((reach_perm turn.reach).mem_iff.mp mem) rfl
  rcases far with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨n,bound,S,steps,hit,final_turn r h (.inl a) leg missing done bound steps hit nof,
      final_turn r h (.inr b) leg missing done bound steps hit nog⟩
  · exact ⟨n,bound,S,steps,hit,final_turn r h (.inr a) leg missing done bound steps hit nof,
      final_turn r h (.inl b) leg missing done bound steps hit nog⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.shielded_gate_repair
