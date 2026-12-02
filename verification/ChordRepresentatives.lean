import SwitchCatalogue
import Mathlib.Data.Finset.Card

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
variable {α : Type} {e : α → α → Bool}
private abbrev Target (e : α → α → Bool) (p : List α) (r z : α) :=
  RootedTargets (fun x y => e x y=true) p r z
private abbrev Outside (e : α → α → Bool) (p q : List α) := ¬∃ n, UpTo e n p q

/-- A representative is a genuine same-support exchange from p. Its
complete rotation component covers every target using the same first chord. -/
def RootCover (e : α → α → Bool) (p : List α) (r z : α) : Prop :=
  ∃ S : Finset (List α), S.card ≤ 2 ∧
    (∀ q ∈ S, q ∈ RootedTargets (fun x y => e x y=true) p r z ∧ ¬∃ n, UpTo e n p q) ∧
    ∀ q, q ∈ RootedTargets (fun x y => e x y=true) p r z →
      (¬∃ n, UpTo e n p q) → ∃ t∈S, ∃ n≤1, UpTo e n t q

/-- At most two of the neighbours of the old tip can carry a new chord. -/
theorem root_cover_of_chords [DecidableEq α] {p : List α} {r z back : α}
    (N : List α) (bound : N.length≤3) (used : back∈N) (W : List α → α → Prop)
    (pick : ∀ q, q∈RootedTargets (fun x y => e x y=true) p r z → (¬∃ n, UpTo e n p q) →
      ∃ a∈N, a≠back ∧ W q a)
    (join : ∀ q t a, q∈RootedTargets (fun x y => e x y=true) p r z →
      t∈RootedTargets (fun x y => e x y=true) p r z →
      (¬∃ n, UpTo e n p q) → (¬∃ n, UpTo e n p t) → W q a → W t a →
      ∃ n≤1, UpTo e n q t) : RootCover e p r z := by
  classical
  let A := N.toFinset.erase back
  have small : A.card≤2 := by
    have size := List.toFinset_card_le N
    rw [show A.card=N.toFinset.card-1 from Finset.card_erase_of_mem (List.mem_toFinset.mpr used)]
    omega
  let F (a : α) (q : List α) := q∈Target e p r z ∧ Outside e p q ∧ W q a
  let live := A.filter fun a => ∃ q, F a q
  have one (a : live) : ∃ q, F a.val q := (Finset.mem_filter.mp a.property).2
  choose rep cert using one
  let S := live.attach.image rep
  have lim : S.card≤2 := calc
    S.card ≤ live.attach.card := Finset.card_image_le
    _ = live.card := Finset.card_attach
    _ ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 2 := small
  refine ⟨S,lim,?_,?_⟩
  · intro q hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(cert u).1,(cert u).2.1⟩
  · intro q hq outside
    obtain ⟨a,mem,neq,way⟩ := pick q hq outside
    have livea : a∈live := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨neq,List.mem_toFinset.mpr mem⟩,q,hq,outside,way⟩
    let idx : live := ⟨a,livea⟩
    exact ⟨rep idx,Finset.mem_image.mpr ⟨idx,Finset.mem_attach _ _,rfl⟩,
      join _ _ a (cert idx).1 hq (cert idx).2.1 outside (cert idx).2.2 way⟩

private theorem target_flip {p q : List α} {r z : α} :
    q∈Target e p.reverse r z ↔ q∈Target e p r z := by
  simp only [Target,RootedTargets,Set.mem_setOf_eq,AtMost,reverse_edges]
  constructor
  · rintro ⟨pm,rest⟩
    exact ⟨(List.reverse_perm p).symm.trans pm,rest⟩
  · rintro ⟨pm,rest⟩
    exact ⟨(List.reverse_perm p).trans pm,rest⟩

private theorem outside_flip {p q : List α} :
    Outside e p.reverse q ↔ Outside e p q := by
  constructor
  · intro h ⟨n,m⟩
    exact h ⟨n,(by simpa only [List.reverse_reverse] using m : UpTo e n p.reverse.reverse q).flip_source⟩
  · intro h ⟨n,m⟩
    exact h ⟨n,m.flip_source⟩

/-- Reversing the source does not affect the component covered by each representative. -/
theorem RootCover.flip {p : List α} {r z : α} (s : RootCover e p.reverse r z) : RootCover e p r z := by
  obtain ⟨S,size,keep,cov⟩ := s
  refine ⟨S,size,?_,?_⟩
  · intro t ht
    obtain ⟨targ,out⟩ := keep t ht
    exact ⟨target_flip.mp targ,outside_flip.mp out⟩
  · intro q hq outside
    exact cov q (target_flip.mpr hq) (outside_flip.mpr outside)

/-- Every representative remaining after reducing both rooted catalogues
is an actual valid exchange. Any omitted target is already in the initial
component or is reachable from one of the representatives, up to reversal. -/
def FourCover (e : α → α → Bool) (p : List α) : Prop :=
  ∃ S : Finset (List α), S.card ≤ 4 ∧
    (∀ q∈S, p.Perm q ∧ q.Chain' (fun x y => e x y=true) ∧ AtMost 2 p q ∧ ¬∃ n, UpTo e n p q) ∧
    ∀ q c d, q.head?=some c → q.getLast?=some d → c≠d → p.Perm q →
      q.Chain' (fun x y => e x y=true) → AtMost 2 p q →
      (∃ n, UpTo e n p q) ∨ ∃ t∈S, ∃ n≤1, UpTo e n t q

theorem four_cover_of_root_covers [DecidableEq α]
    (sym : ∀ u v, e u v=true → e v u=true)
    (sub : Subcubic e) (ir : ∀ z, e z z=false)
    (tri : ∀ a b c, e a b=true → e b c=true → ¬e c a=true)
    (sq : SquareFree (fun u v => e u v=true)) (neighbors : α → List α)
    (nb : ∀ x t, t∈neighbors x ↔ e x t=true) (degree : ∀ x, (neighbors x).length≤3)
    {p : List α} {a b u v : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (pa : p.head?=some a) (pb : p.getLast?=some b) (ab : a≠b)
    (left : s(a,u)∈edges p) (right : s(b,v)∈edges p)
    (front : RootCover e p a b) (back : RootCover e p.reverse b a) : FourCover e p := by
  classical
  obtain ⟨A,sa,ka,ca⟩ := front
  obtain ⟨B,sb,kb,cb⟩ := back.flip
  let S := A ∪ B
  have small : S.card ≤ 4 := (Finset.card_union_le ..).trans (Nat.add_le_add sa sb)
  refine ⟨S,small,?_,?_⟩
  · intro q inc
    have valid {r z} (h : q∈Target e p r z ∧ Outside e p q) :
        p.Perm q ∧ q.Chain' (fun x y => e x y=true) ∧ AtMost 2 p q ∧ Outside e p q :=
      ⟨h.1.1,h.1.2.1,h.1.2.2.2.2.1,h.2⟩
    exact (Finset.mem_union.mp inc).elim (fun h => valid (ka q h)) (fun h => valid (kb q h))
  · intro q c d qc qd cd pm lq cost
    by_cases good : ∃ n, UpTo e n p q
    · exact .inl good
    right
    have norm := (component_escape_catalogue sym sub ir tri sq neighbors nb degree nd lp pa pb ab left right).2.2
    have either := norm q c d qc qd cd pm lq cost good
    have cover {w : List α} (mem : w∈Target e p a b ∪ Target e p b a) (outside : Outside e p w) :
        ∃ t∈S, ∃ n≤1, UpTo e n t w := by
      rcases mem with ha|hb
      · obtain ⟨t,ht,n,lim,h⟩ := ca w ha outside
        exact ⟨t,Finset.mem_union_left _ ht,n,lim,h⟩
      · obtain ⟨t,ht,n,lim,h⟩ := cb w hb outside
        exact ⟨t,Finset.mem_union_right _ ht,n,lim,h⟩
    rcases either with direct|flipped
    · exact cover direct good
    · obtain ⟨t,ht,n,lim,h⟩ := cover flipped (fun ⟨j,w⟩ => good ⟨j,w.flip_target⟩)
      exact ⟨t,ht,n,lim,h.flip_target⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.root_cover_of_chords
#print axioms CubicTrap.SwitchGeometry.four_cover_of_root_covers
