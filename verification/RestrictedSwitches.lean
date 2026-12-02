import FourSwitches

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
variable {α : Type} {e : α → α → Bool}
open private target_flip outside_flip from ChordRepresentatives

/-- The representatives themselves satisfy the specified target predicate. -/
def RestrictedRoot (e : α → α → Bool) (D : List α → Prop) (p : List α) (r z : α) : Prop :=
  ∃ S : Finset (List α), S.card≤2 ∧
    (∀ q∈S, q∈RootedTargets (fun x y => e x y=true) p r z ∧ D q ∧ ¬∃ n, UpTo e n p q) ∧
    ∀ q, q∈RootedTargets (fun x y => e x y=true) p r z → D q →
      (¬∃ n, UpTo e n p q) → ∃ t∈S, ∃ n≤1, UpTo e n t q

def RestrictedFour (e : α → α → Bool) (D : List α → Prop) (p : List α) : Prop :=
  ∃ S : Finset (List α), S.card≤4 ∧
    (∀ q∈S, p.Perm q ∧ q.Chain' (fun x y => e x y=true) ∧ AtMost 2 p q ∧ D q ∧ ¬∃ n, UpTo e n p q) ∧
    ∀ q c d, q.head?=some c → q.getLast?=some d → c≠d → p.Perm q →
      q.Chain' (fun x y => e x y=true) → AtMost 2 p q → D q →
      (∃ n, UpTo e n p q) ∨ ∃ t∈S, ∃ n≤1, UpTo e n t q

theorem rooted_restricted_switches [DecidableEq α]
    (D : List α → Prop)
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u, e u u=false)
    (tri : ∀ u v w, e u v=true → e v w=true → ¬e w u=true)
    (neighbors : α → List α) (nb : ∀ u v, v∈neighbors u ↔ e u v=true)
    (degree : ∀ u, (neighbors u).length≤3)
    {p : List α} {r z back : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z) (pred : Uses p z back) : RestrictedRoot e D p r z := by
  classical
  let slots := (neighbors z).toFinset.erase back
  have small : slots.card≤2 := by
    rw [show slots.card=(neighbors z).toFinset.card-1 from Finset.card_erase_of_mem
      (List.mem_toFinset.mpr ((nb _ _).mpr (uses_legal sym lp pred)))]
    have len := List.toFinset_card_le (neighbors z)
    have cap := degree z
    omega
  let F (a : α) (q : List α) : Prop := q ∈ RootedTargets (fun x y => e x y=true) p r z ∧
    D q ∧ (¬∃ n, UpTo e n p q) ∧ Via p q z a
  let live := slots.filter fun a => ∃ q, F a q
  have one (a : live) : ∃ q, F a.val q := (Finset.mem_filter.mp a.property).2
  choose rep cert using one
  let S := live.attach.image rep
  have lim : S.card≤2 := calc
    S.card ≤ live.attach.card := Finset.card_image_le
    _ = live.card := Finset.card_attach
    _ ≤ slots.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 2 := small
  refine ⟨S,lim,?_,?_⟩
  · intro q hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(cert u).1,(cert u).2.1,(cert u).2.2.1⟩
  · intro q hq dq outside
    obtain ⟨a,mem,neq,way⟩ := select_chord sym ir tri nd lp ph pz hq pred
    have livea : a∈live := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨neq,List.mem_toFinset.mpr ((nb _ _).mpr mem)⟩,q,hq,dq,outside,way⟩
    let idx : live := ⟨a,livea⟩
    refine ⟨rep idx,Finset.mem_image.mpr ⟨idx,Finset.mem_attach _ _,rfl⟩,?_⟩
    rcases chord_equivalent sym sub nd lp ph pz (cert idx).1 hq (cert idx).2.2.1 outside
      (cert idx).2.2.2 way with same|step
    · rw [same]; exact ⟨0,by decide,.inl .start⟩
    · exact ⟨1,le_rfl,.inl (.right .start step)⟩

/-- The square-free hypothesis is needed only to normalize outside targets
at one retained end. This form also applies to any reversal-invariant class
on which that normalization has been proved separately. -/
theorem four_restricted_switches [DecidableEq α]
    (D : List α → Prop) (dr : ∀ q,D q → D q.reverse)
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u, e u u=false)
    (tri : ∀ u v w, e u v=true → e v w=true → ¬e w u=true)
    (neighbors : α → List α) (nb : ∀ u v, v∈neighbors u ↔ e u v=true)
    (degree : ∀ u, (neighbors u).length≤3)
    {p : List α} {r z u v : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z) (left : Uses p r u) (right : Uses p z v)
    (norm : ∀ q c d, q.head?=some c → q.getLast?=some d → c≠d → p.Perm q →
      q.Chain' (fun x y => e x y=true) → AtMost 2 p q → D q → (¬∃ n, UpTo e n p q) →
      let U := RootedTargets (fun x y => e x y=true) p r z ∪ RootedTargets (fun x y => e x y=true) p z r
      q∈U ∨ q.reverse∈U) : RestrictedFour e D p := by
  classical
  obtain ⟨A,sa,ka,ca⟩ := rooted_restricted_switches D sym sub ir tri neighbors nb degree nd lp ph pz right
  obtain ⟨B,sb,kb,cb⟩ := rooted_restricted_switches D sym sub ir tri neighbors nb degree (List.nodup_reverse.mpr nd)
    (List.chain'_reverse.mpr (lp.imp (fun _ _ h => sym _ _ h)))
    (by simpa only [List.head?_reverse] using pz) (by simpa only [List.getLast?_reverse] using ph)
    (by simpa only [Uses,reverse_edges] using left)
  let S := A∪B
  have lim : S.card≤4 := (Finset.card_union_le ..).trans (Nat.add_le_add sa sb)
  refine ⟨S,lim,?_,?_⟩
  · intro q inc
    have valid {a b} (qt : q∈RootedTargets (fun x y => e x y=true) p a b) (ok : D q)
        (out : ¬∃ n, UpTo e n p q) := And.intro qt.1
          (And.intro qt.2.1 (And.intro qt.2.2.2.2.1 (And.intro ok out)))
    rcases Finset.mem_union.mp inc with ha|hb
    · obtain ⟨t,d,o⟩ := ka q ha
      exact valid t d o
    · obtain ⟨t,d,o⟩ := kb q hb
      exact valid (target_flip.mp t) d (outside_flip.mp o)
  · intro q c d qc qd cd perm legal budget dq
    by_cases good : ∃ n, UpTo e n p q
    · exact .inl good
    right
    have cover {w : List α}
        (mem : w∈RootedTargets (fun x y => e x y=true) p r z ∪ RootedTargets (fun x y => e x y=true) p z r)
        (dw : D w) (out : ¬∃ n, UpTo e n p w) : ∃ t∈S, ∃ n≤1, UpTo e n t w := by
      rcases mem with ha|hb
      · obtain ⟨t,ht,n,l,m⟩ := ca w ha dw out
        exact ⟨t,Finset.mem_union_left _ ht,n,l,m⟩
      · obtain ⟨t,ht,n,l,m⟩ := cb w (target_flip.mpr hb) dw (outside_flip.mpr out)
        exact ⟨t,Finset.mem_union_right _ ht,n,l,m⟩
    rcases norm q c d qc qd cd perm legal budget dq good with direct|rev
    · exact cover direct dq good
    · obtain ⟨t,ht,n,l,m⟩ := cover rev (dr q dq) (fun ⟨j,w⟩ => good ⟨j,w.flip_target⟩)
      exact ⟨t,ht,n,l,m.flip_target⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.four_restricted_switches
