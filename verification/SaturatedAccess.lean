import SaturatedTable
import SaturatedStrands

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- Retaining the root, the local exchange exposes v with no change in
the multiset of matching edges. -/
def TipAccess (g : Frame α ι e) (P : List α) (v : α) : Prop :=
  ∃ Q, P.Perm Q ∧ Q.head?=P.head? ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧
    Q.getLast?=some v

/-- Retaining the root, one final rotation exposes the prescribed mate
and drops exactly the prescribed matching edge. -/
def MateAccess (g : Frame α ι e) (P : List α) (v : α) : Prop :=
  ∃ Q T, P.Perm Q ∧ Q.head?=P.head? ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧
    T∈rightMoves e Q ∧ T.getLast?=some (g.mate v) ∧
    matchingEdges g.mate Q=matchingEdges g.mate T+{s(v,g.mate v)}

private theorem exit_drop (g : Frame α ι e) {Q : List α} {v : α} (leg : EdgeChain e Q)
    (out : PortExit g Q v) : ∃ T, T∈rightMoves e Q ∧ T.getLast?=some (g.mate v) ∧
    matchingEdges g.mate Q=matchingEdges g.mate T+{s(v,g.mate v)} := by
  obtain ⟨T,mv,lt,score⟩ := out
  cases lq : Q.getLast? with
  | none => simp [rightMoves,lq] at mv
  | some z =>
    refine ⟨T,mv,lt,?_⟩
    rcases right_trichotomy g leg mv lq lt with h|h|h
    · have eqv := congrArg Multiset.card h.2
      simp only [matching_card] at eqv
      omega
    · have eqv := congrArg Multiset.card h.2
      simp only [matching_card,Multiset.card_add,Multiset.card_singleton] at eqv
      omega
    · rw [g.invol,Sym2.eq_swap (a:=g.mate v) (b:=v)] at h
      exact h.2

/-- Which port is joined to the prefix and which two pairs of ports
are connected by the two actual oriented exterior excursions. -/
def HasPairing (g : Frame α ι e) (B : Rim e g.mate) (P : List α) (k a b c d : Port) : Prop :=
  ∃ A X Y, A.getLast?=some (B.f k) ∧ P=path B A ⟨(a,b),X⟩ ⟨(c,d),Y⟩

/-- The full local table lifts to actual labelled paths from an arbitrary
saturated endpoint; no disjointness hypothesis on the other endpoint is
needed. -/
theorem saturated_exposures (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : EdgeChain e P) (last : P.getLast?=some (B.f 0))
    (sat : ∀i, Uses P (B.f i) (g.mate (B.f i))) :
    ∃ k a b c : Port, [k,a,b,c,0].Nodup ∧ HasPairing g B P k a b c 0 ∧
      (∀t : Port, tipMask k (a,b) (c,0) t=true → TipAccess g P (B.f t)) ∧
      (∀t : Port, exitMask k (a,b) (c,0) t=true → MateAccess g P (B.f t)) ∧
      (∀t : Port, t≠k → TipAccess g P (B.f t) ∨ MateAccess g P (B.f t)) := by
  obtain ⟨k,a,b,c,A,X,Y,d,_,_,head,defP⟩ := saturated_strands_of_last g B nd leg last sat
  let I : Strand α := ⟨(a,b),X⟩
  let J : Strand α := ⟨(c,0),Y⟩
  change P=path B A I J at defP
  subst P
  have first (t : Port) (ok : tip k (a,b) (c,0) t=true) : TipAccess g (path B A I J) (B.f t) :=
    (realize_at_root g B A I J (t:=t) head leg).1 ok
  have second (t : Port) (ok : exitPort k (a,b) (c,0) t=true) : MateAccess g (path B A I J) (B.f t) := by
    obtain ⟨Q,pm,headQ,cost,chain,matching,out⟩ := (realize_at_root g B A I J (t:=t) head leg).2 ok
    obtain ⟨T,mv,hl,drop⟩ := exit_drop g chain out
    exact ⟨Q,T,pm,headQ,cost,chain,matching,mv,hl,drop⟩
  exact ⟨k,a,b,c,d,⟨A,X,Y,head,rfl⟩,fun t hit => first t ((port_table _ _ _ _ _ d t).1.trans hit),
    fun t hit => second t ((port_table _ _ _ _ _ d t).2.trans hit),
    fun t nt => (covers d nt).imp (first t) (second t)⟩

theorem TipAccess.finish (g : Frame α ι e) {P : List α} {v h : α}
    (path : TipAccess g P v) (near : e v h=true) : TwoExchangeExposure e P h := by
  obtain ⟨Q,pm,_,cost,chain,_,last⟩ := path
  exact ⟨P,Q,.start,pm,cost,chain,Q,v,.start,.inr last,near⟩

theorem MateAccess.finish (g : Frame α ι e) {P : List α} {v h : α}
    (path : MateAccess g P v) (near : e (g.mate v) h=true) : TwoExchangeExposure e P h := by
  obtain ⟨Q,T,pm,_,cost,chain,_,mv,last,_⟩ := path
  exact ⟨P,Q,.start,pm,cost,chain,T,g.mate v,.right .start mv,.inr last,near⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.saturated_exposures
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.MateAccess.finish
