import PentFloor

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating PentEscape
open private CubicTrap.PentagonFactor.tip CubicTrap.PentagonFactor.recover from PentagonPlateau

variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

private theorem simple_route {β : Type} {R : β → β → Prop} {p q : β}
    (h : Relation.ReflTransGen R p q) :
    ∃ l, List.Chain R p l ∧ (p::l).Nodup ∧ (p::l).getLast? = some q := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil,by simp,rfl⟩
  | @head a b step _ ih =>
    obtain ⟨l,chain,nd,last⟩ := ih
    by_cases inside : a ∈ b::l
    · obtain ⟨s,t,cut⟩ := List.append_of_mem inside
      have lr : (s ++ a::t).Chain' R := cut ▸ chain
      have dn : (s ++ a::t).Nodup := cut ▸ nd
      have tail : (a::t).getLast? = some q := by
        rw [cut,List.getLast?_append_of_ne_nil _ (by simp)] at last
        exact last
      exact ⟨t,(List.chain'_append.mp lr).2.1,(List.nodup_append.mp dn).2.1,tail⟩
    · exact ⟨b::l,.cons step chain,List.nodup_cons.mpr ⟨inside,nd⟩,by simpa using last⟩

abbrev QuietStep (g : Frame α ι e) (r t : List α) := t ∈ rightMoves e r ∧
    matchingEdges g.mate r = matchingEdges g.mate t

private theorem lift_chain {p q : List α} {l : List (List α)} (h : List.Chain (QuietStep g) p l)
    (last : (p::l).getLast? = some q) :
    RightRun e g.mate (matchCount g.mate p) l.length p q := by
  induction l generalizing p with
  | nil =>
    have eqv : p=q := Option.some.inj last
    subst q
    exact .start le_rfl
  | cons b l ih =>
    obtain ⟨step,path⟩ := List.chain_cons.mp h
    have same := congrArg Multiset.card step.2
    simp only [matching_card] at same
    have first : RightRun e g.mate (matchCount g.mate p) 1 p b :=
      .step (.start le_rfl) step.1 same.le
    have rest := ih path (by simpa using last)
    rw [←same] at rest
    simpa only [List.length_cons,Nat.add_comm 1] using first.append rest

/-- A short neutral segment with every intermediate ordering exhibited. -/
theorem Quiet.short_states {p q : List α} (h : Quiet g p q) (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) :
    ∃ l : List (List α), l.length ≤ 4 ∧ List.Chain (QuietStep g) p l ∧
      (p::l).getLast? = some q ∧ ∀ v ∈ p::l, Quiet g p v := by
  classical
  obtain ⟨l,chain,simple,last⟩ := simple_route h
  have all (v) (hv : v ∈ p::l) : Quiet g p v := by
    rcases List.mem_cons.mp hv with rfl|inside
    · exact .refl
    · exact chain.induction (Quiet g p) l (by intro x y move state; exact state.tail move) .refl v inside
  let code := fun r : List α => CubicTrap.PentagonFactor.tip g r.getLast?
  have inj : ∀ a ∈ p::l, ∀ b ∈ p::l, code a = code b → a=b := by
    intro a ha b hb eqv
    have ra := all a ha
    have rb := all b hb
    have pa := reach_perm ra.root.reach
    have pb := reach_perm rb.root.reach
    exact path_rigidity g (pa.nodup_iff.mpr nd) (pb.nodup_iff.mpr nd)
      (reach_path g.symm legal ra.root.reach) (reach_path g.symm legal rb.root.reach)
      (pa.trans pb.symm) (ra.root.head.trans rb.root.head.symm)
      (CubicTrap.PentagonFactor.recover ((Quiet.block g legal ra).symm.trans (Quiet.block g legal rb)) eqv)
      (ra.signature.symm.trans rb.signature)
  have bound := (simple.map_on inj).length_le_card
  simp only [List.length_map,List.length_cons,Fintype.card_fin] at bound
  exact ⟨l,by omega,chain,last,all⟩

/-- Every rooted neutral segment can be shortened to at most four rotations.
The first vertex, last ordering and exact matching are preserved. -/
theorem Quiet.short {p q : List α} (h : Quiet g p q) (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) :
    ∃ n ≤ 4, RightRun e g.mate (matchCount g.mate p) n p q := by
  obtain ⟨l,bound,chain,last,_⟩ := h.short_states nd legal
  exact ⟨l.length,bound,lift_chain chain last⟩

theorem short_route {p r t : List α} {u : α} (quiet : Quiet g p r) (cross : Cross g r t u)
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true)) :
    ∃ n ≤ 5, RightRun e g.mate (matchCount g.mate p-1) n p t := by
  obtain ⟨n,bound,run⟩ := quiet.short nd legal
  have eqv := congrArg Multiset.card quiet.signature
  simp only [matching_card] at eqv
  have s := cross.score
  exact ⟨n+1,by omega,.step (run.lower (Nat.sub_le ..)) cross.move (by omega)⟩

theorem Crossings.short {p q : List α} {d} (h : Crossings g p d q)
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true)) :
    ∃ n ≤ 5*d, RightRun e g.mate (matchCount g.mate p-d) n p q := by
  induction h with
  | start => exact ⟨0,by omega,.start (by omega)⟩
  | step _ quiet cross ih =>
    obtain ⟨n,bound,first⟩ := ih
    have hr := first.rotations.reach
    obtain ⟨m,cost,second⟩ := short_route quiet cross ((reach_perm hr).nodup_iff.mpr nd)
      (reach_path g.symm legal hr)
    exact ⟨n+m,by omega,append_relative first second⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.Crossings.short
