import PhysicalPortEscape

namespace CubicTrap.PentagonFactor.TileCertificate
open Posa PosaExchange Alternating PentEscape
open private lift_turn physical_tip from TipKernel
variable {α : Type} {e : α → α → Bool}

private theorem counted_replay (word : Nat → List α) (site : Nat → α)
    (single : ∀j,j<30 → word j=[site j]) (edge : Nat → Nat → Bool)
    (legal : ∀u v,edge u v=true → e (site u) (site v)=true)
    (q : List Token) (is : List Nat) {v : List Token} (cert : replay edge q is=some v) :
    Rotations e is.length (expand word q) (expand word v) := by
  induction is generalizing q with
  | nil =>
    have eqv : q=v := Option.some.inj cert
    exact eqv ▸ (.start : Rotations e 0 (expand word q) (expand word q))
  | cons k ks ih =>
    cases one : turn edge q k with
    | none => simp [replay,one] at cert
    | some y =>
      have rest := ih y (by simpa [replay,one] using cert)
      have first : Rotations e 1 (expand word q) (expand word y) :=
        .right .start (lift_turn word site single edge legal one)
      simpa [Nat.add_comm] using first.trans rest

/-- At most eight genuine rotations of the physical suffix are needed
to expose the terminal colour selected by a valid extremal layout. -/
theorem eight_turn_exit (l : Layout) (inj : Function.Injective l.visit)
    (par : ∀k,(l.visit k).val%2=0 ↔ k.val<3)
    (adj : ∀k,l.egress k=l.ingress k+1 ∨ l.egress k=l.ingress k-1)
    (equal : ∀k : Mark,k≠2 → k≠5 → l.egress k=l.ingress (k+1))
    (outside : ∀k : Mark,k≠2 → k≠5 → l.egress k=2 ∨ l.egress k=3) (valid : passes l=true)
    (word : Nat → List α) (site : Nat → α) (single : ∀j,j<30 → word j=[site j])
    (legal : ∀u v,chord u v=true → e (site u) (site v)=true) :
    ∃n≤8,∃Q z, Rotations e n (expand word (initial l)) Q ∧
      Rooted e (expand word (initial l)) Q ∧ Q.getLast?=some (site z) ∧ terminal l z=true := by
  obtain ⟨ev,od,s,t,a,b,c,d,form⟩ := layout_is_encoded l inj par adj equal outside
  obtain ⟨seq,len,validRun⟩ := bounded_exit_script ev od s t a b c d (form.symm ▸ valid)
  have ok : accepts l seq=true := form ▸ validRun
  cases result : replay chord (initial l) seq with
  | none => simp [accepts,result] at ok
  | some q =>
    cases last : q.getLast? with
    | none => simp [accepts,result,last] at ok
    | some endp =>
      have flag : terminal l endp.1=true := by simpa [accepts,result,last] using ok
      obtain ⟨rr,tip⟩ := replay_tip word site single chord legal _ _ result last (terminal_cases l flag).1
      exact ⟨seq.length,len,_,_,counted_replay word site single chord legal _ _ result,rr,tip,flag⟩

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.eight_turn_exit
