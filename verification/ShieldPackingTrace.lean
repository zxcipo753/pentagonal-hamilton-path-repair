import ShieldPacking
import ArmFive
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
open private prefix_uses from ArmFive
variable {α ι : Type} {e : α → α → Bool}

/-- The entire path realizes a hit or an exterior contact at a specified
physical end. Every preceding rotation keeps the marked matching edge absent. -/
theorem protected_two_end_contact [DecidableEq α] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) (f : α) (L M R : List α) {l r : α} (D : Set ι)
    (lh : L.head?=some l) (rh : R.head?=some r)
    (nd : ((L.reverse++M)++R).Nodup) (legal : EdgeChain e ((L.reverse++M)++R))
    (ld : 2≤L.length) (rd : 2≤R.length) (safe : ¬Uses ((L.reverse++M)++R) f (g.mate f))
    (one : ¬HasCyclePair g.quotientGraph (denseComplement g L l D ∪ denseComplement g R r D)) :
    ∃ T z, GuardedTurns e (fun Z => ¬Uses Z f (g.mate f)) ((L.reverse++M)++R) T ∧
      (T.head?=some z ∧ (g.block z∈D ∨ ∃ x∉L,e z x=true ∧ s(z,x)≠s(f,g.mate f)) ∨
       T.getLast?=some z ∧ (g.block z∈D ∨ ∃ x∉R,e z x=true ∧ s(z,x)≠s(f,g.mate f))) := by
  have pn := List.nodup_append.mp nd
  have paths := List.chain'_append.mp legal
  have lcl := List.chain'_append.mp paths.1
  have lnd := List.nodup_append.mp pn.1
  have ll : EdgeChain e L := (List.chain'_reverse.mp lcl.1).imp (fun _ _ a => g.symm _ _ a)
  have ls : ¬Uses L f (g.mate f) := by
    intro h
    have reversed := prefix_uses (R.reverse++M.reverse) h
    apply safe
    simpa only [←reverse_edges ((L.reverse++M)++R), Uses, List.reverse_append,List.reverse_reverse,
      ←List.append_assoc] using reversed
  have rs : ¬Uses R f (g.mate f) := fun h => safe (prefix_uses _ h)
  have cut : ∀{x}, x∈L → x∈R → False := fun a b =>
    pn.2.2 (List.mem_append_left _ (List.mem_reverse.mpr a)) b
  have pick {A : List α} (pos : ArmArrival g f A D) : ∃Z z, ShieldRoot g f A Z ∧
      Z.getLast?=some z ∧ (g.block z∈D ∨ ∃x∉A,e z x=true ∧ s(z,x)≠s(f,g.mate f)) := by
    rcases pos with ⟨Z,z,x,t,tail,out,edge,notShield⟩|⟨b,⟨Z,z,t,tail,blk⟩,mem⟩
    · exact ⟨Z,z,t,tail,.inr ⟨x,out,edge,notShield⟩⟩
    · exact ⟨Z,z,t,tail,.inl (blk ▸ mem)⟩
  rcases protected_two_arm_arrival g simple f D lh rh cut (List.nodup_reverse.mp lnd.1) pn.2.1
      ll paths.2.1 ld rd ls rs one with h|h
  · obtain ⟨U,z,t,last,hit⟩ := pick h
    have un : U.reverse≠[] := by simpa using (show U≠[] by rintro rfl; simp at last)
    have run := shielded_trace safe (join_rooted_arms L M R U R t.deleted .refl)
    refine ⟨_,z,run,.inl ⟨?_,hit⟩⟩
    simpa only [List.append_assoc,List.head?_append_of_ne_nil _ un,List.head?_reverse] using last
  · obtain ⟨V,z,t,last,hit⟩ := pick h
    have vn : V≠[] := by rintro rfl; simp at last
    exact ⟨_,z,shielded_trace safe (join_rooted_arms L M R L V .refl t.deleted),
      .inr ⟨(List.getLast?_append_of_ne_nil _ vn).trans last,hit⟩⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_two_end_contact
