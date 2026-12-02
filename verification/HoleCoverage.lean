import HoleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace CubicTrap.HoleSubdivision
open SharpRepair
variable {α β : Type} {μ : Sym2 α → Option β}

theorem tag_occurs (p : List α) (i : β) :
    Sum.inr i ∈ expand μ p ↔ ∃ f ∈ edges p, μ f=some i := by
  induction p with
  | nil => simp [expand,edges]
  | cons x t ih =>
    cases t with
    | nil => simp [expand,edges]
    | cons y t =>
      change Sum.inr i ∈ Sum.inl x :: (link μ x y ++ expand μ (y::t)) ↔ _
      simp only [List.mem_cons,Sum.inr_ne_inl,false_or,List.mem_append,ih,edges,
        Multiset.singleton_add,Multiset.mem_cons]
      cases h : μ s(x,y) with
      | none =>
        simp [link,h]
      | some m =>
        simp [link,h]
        aesop

theorem covers_of_tags {p : List α} (unique : ∀ f g i, μ f=some i → μ g=some i → f=g)
    (used : ∀ i : β, Sum.inr i ∈ expand μ p) : Covers μ p := by
  intro f mf
  cases hi : μ f with
  | none => simp [hi] at mf
  | some i =>
    obtain ⟨g,mem,hg⟩ := (tag_occurs p i).mp (used i)
    exact (unique f g i hi hg) ▸ mem

namespace HoleGraph
open scoped Classical
variable {V : Type} (G : SimpleGraph V) (h : V)

private theorem from_mark {f : Sym2 (Old G h)} {i : New G h} (hf : mark G h f=some i) :
    between G h f i := by
  classical
  unfold mark at hf
  split at hf
  · rename_i yes
    exact (Option.some.inj hf) ▸ yes.choose_spec
  · contradiction

/-- In a cubic graph every neighbour of the hole has exactly two remaining
neighbours. A marked vertex therefore labels a unique suppressed edge. -/
theorem unique_mark [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v, G.degree v=3)
    (f g : Sym2 (Old G h)) (m : New G h) (hf : mark G h f=some m)
    (hg : mark G h g=some m) : f=g := by
  classical
  obtain ⟨a,b,ne,rfl,am,bm⟩ := from_mark G h hf
  obtain ⟨c,d,ne',rfl,cm,dm⟩ := from_mark G h hg
  let N := (G.neighborFinset m.val).erase h
  have size : N.card=2 := by
    dsimp only [N]
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset ..).mpr m.property.symm),G.card_neighborFinset_eq_degree,cubic]
  obtain ⟨j,k,jk,parts⟩ := Finset.card_eq_two.mp size
  have inN (x : Old G h) (adj : G.Adj x.val m.val) : x.val=j ∨ x.val=k := by
    have mem : x.val ∈ N := Finset.mem_erase.mpr ⟨x.property.1,(G.mem_neighborFinset ..).mpr adj.symm⟩
    simpa [parts] using mem
  have pair (u v : Old G h) (uv : u≠v) (um : G.Adj u.val m.val) (vm : G.Adj v.val m.val) :
      s(u.val,v.val)=s(j,k) := by
    rcases inN u um with uj|uk <;> rcases inN v vm with vj|vk
    · exact (uv (Subtype.ext (uj.trans vj.symm))).elim
    · rw [uj,vk]
    · rw [uk,vj];exact Sym2.eq_swap
    · exact (uv (Subtype.ext (uk.trans vk.symm))).elim
  have eqv := (pair a b ne am bm).trans (pair c d ne' cm dm).symm
  rcases Sym2.eq_iff.mp eqv with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext ac,Subtype.ext bd⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext ad,Subtype.ext bc⟩)

private theorem project_nodup (p : List (Tag α β)) (nd : p.Nodup) : (project p).Nodup := by
  induction p with
  | nil => simp [project]
  | cons a p ih =>
    obtain ⟨absent,sub⟩ := List.nodup_cons.mp nd
    cases a with
    | inr => exact ih sub
    | inl x =>
      apply List.nodup_cons.mpr
      constructor
      · intro mem
        obtain ⟨w,hw,eqv⟩ := List.mem_filterMap.mp mem
        cases w with
        | inr => contradiction
        | inl w => exact absent ((Option.some.inj eqv) ▸ hw)
      · exact ih sub

/-- With all other vertices present, a core path omitting even one marked
edge yields a two-ended rotation repair of the given punctured ordering. -/
theorem core_omission_exposes [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5 ≤ G.egirth)
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => raw G h a b=true))
    (spans : ∀ i : New G h, Sum.inr i∈p) {a z : Old G h}
    (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z))
    {q : List (Old G h)} (run : Posa.Reach (core G h) (project p) q)
    (miss : ¬Covers (mark G h) q) : exposed (raw G h) p := by
  have expand_back := recover (model G h large) nd legal first last
  have covers := covers_of_tags (p:=project p) (unique_mark G h cubic)
    (fun i => by rw [expand_back]; exact spans i)
  exact expand_back ▸ omission_repairs G h (project_nodup p nd) covers run miss

end HoleGraph
end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_omission_exposes
