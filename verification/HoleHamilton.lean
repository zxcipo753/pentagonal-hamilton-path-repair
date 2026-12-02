import HoleCoverage
import Transport
import ReachPath

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange Alternating
open private map_rightMoves from Transport
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

noncomputable def edge (a b : V) : Bool := decide (G.Adj a b)

theorem vertex_ne (t : Tag (Old G h) (New G h)) : vertex G h t ≠ h := by
  cases t with
  | inl a => exact a.property.1
  | inr i => exact i.property.ne.symm

theorem vertex_inj : Function.Injective (vertex G h) := by
  rintro (a|i) (b|j) eqv
  · exact congrArg Sum.inl (Subtype.ext eqv)
  · change a.val=j.val at eqv
    exact (a.property.2 (eqv.symm ▸ j.property)).elim
  · change i.val=b.val at eqv
    exact (b.property.2 (eqv ▸ i.property)).elim
  · exact congrArg Sum.inr (Subtype.ext eqv)

/-- Every actual path omitting the hole has a unique encoding as old and
subdivision vertices; this construction chooses its encoding in order. -/
theorem encode_path (p : List V) (absent : h∉p) :
    ∃ t : List (Tag (Old G h) (New G h)), t.map (vertex G h)=p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a p ih =>
    have nh : h ≠ a ∧ h ∉ p := by simpa using absent
    obtain ⟨t,rfl⟩ := ih nh.2
    by_cases adj : G.Adj h a
    · exact ⟨Sum.inr ⟨a,adj⟩::t,rfl⟩
    · exact ⟨Sum.inl ⟨a,Ne.symm nh.1,adj⟩::t,rfl⟩

theorem map_run {p q} (r : Reach (raw G h) p q) :
    Reach (edge G) (p.map (vertex G h)) (q.map (vertex G h)) := by
  have moves (a : List _) : rightMoves (edge G) (a.map (vertex G h)) =
      (rightMoves (raw G h) a).map (List.map (vertex G h)) :=
    map_rightMoves _ _ _ _ (fun _ _ _ _ => rfl)
  induction r with
  | start => exact .start
  | right h m ih =>
    exact .right ih (by rw [moves]; exact List.mem_map_of_mem m)
  | left h m ih =>
    rw [List.map_reverse]
    apply Reach.left ih
    rw [←List.map_reverse,moves]
    exact List.mem_map_of_mem m

/-- The result of legal rotations followed by attaching h at an endpoint. -/
def HamiltonRepair (p : List V) : Prop :=
  ∃ q w : List V, Reach (edge G) p q ∧ (w=h::q ∨ w=q++[h]) ∧
    w.Nodup ∧ w.Chain' G.Adj ∧ ∀ v, v∈w

theorem exposed_repairs {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => raw G h a b=true)) (span : ∀ t, t∈p)
    (hit : exposed (raw G h) p) : HamiltonRepair G h (p.map (vertex G h)) := by
  obtain ⟨r,rr,m,ends⟩ := hit
  let q := r.map (vertex G h)
  have sr := reach_perm rr
  have reach := map_run G h rr
  have nq : q.Nodup := (sr.nodup_iff.mpr nd).map (vertex_inj G h)
  have ne : h∉q := by
    intro mem
    obtain ⟨s,_,eqv⟩ := List.mem_map.mp mem
    exact vertex_ne G h s eqv
  have path : q.Chain' G.Adj := by
    have lr := reach_path (fun a b e => decide_eq_true ((of_decide_eq_true e : G.Adj (vertex G h a) (vertex G h b)).symm)) legal rr
    exact (List.chain'_map _).mpr (lr.imp (fun a b e => (of_decide_eq_true e : G.Adj (vertex G h a) (vertex G h b))))
  have cover (v : V) (vh : v≠h) : v∈q := by
    by_cases adj : G.Adj h v
    · let t : Tag (Old G h) (New G h) := .inr ⟨v,adj⟩
      exact List.mem_map.mpr ⟨t,sr.mem_iff.mpr (span t),rfl⟩
    · let t : Tag (Old G h) (New G h) := .inl ⟨v,vh,adj⟩
      exact List.mem_map.mpr ⟨t,sr.mem_iff.mpr (span t),rfl⟩
  rcases ends with left|right
  · refine ⟨q,h::q,reach,.inl rfl,List.nodup_cons.mpr ⟨ne,nq⟩,?_,?_⟩
    · have tip : q.head?=some m.val := by simp [q,left,vertex]
      refine List.chain'_cons'.mpr ⟨?_,path⟩
      intro y hy
      rw [tip] at hy
      exact (Option.mem_some_iff.mp hy) ▸ m.property
    · intro v; by_cases vh : v=h
      · simp [vh]
      · exact .tail _ (cover v vh)
  · refine ⟨q,q++[h],reach,.inr rfl,?_,?_,?_⟩
    · simpa [List.nodup_append,ne] using nq
    · have tip : q.getLast?=some m.val := by simp [q,right,vertex]
      refine List.chain'_append.mpr ⟨path,by simp,?_⟩
      intro x hx y hy
      simp [tip] at hx
      simp at hy
      subst x;subst y
      exact m.property.symm
    · intro v; by_cases vh : v=h
      · simp [vh]
      · exact List.mem_append_left _ (cover v vh)

/-- On an actual punctured Hamilton ordering in a finite cubic graph of
girth at least five, loss of one marked edge anywhere in the full core
rotation component gives an explicit spanning endpoint extension at h. -/
theorem hamilton_of_core_omission [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5 ≤ G.egirth)
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => raw G h a b=true)) (span : ∀ t, t∈p)
    {a z : Old G h} (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z))
    {q : List (Old G h)} (r : Reach (core G h) (project p) q) (miss : ¬Covers (mark G h) q) :
    HamiltonRepair G h (p.map (vertex G h)) :=
  exposed_repairs G h nd legal span
    (core_omission_exposes G h cubic large nd legal (fun i => span (.inr i)) first last r miss)

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.hamilton_of_core_omission
