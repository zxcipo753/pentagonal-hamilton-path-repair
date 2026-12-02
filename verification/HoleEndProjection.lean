import HoleProjection
import CostBounds

namespace CubicTrap.HoleSubdivision
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private forget forget_pieces pieces_edges fmap_add fmap_singleton from HoleExchange
open scoped Classical
variable {α β : Type} {μ : Sym2 α → Option β} {raw : Tag α β → Tag α β → Bool}

/-- For orderings of equal length the exchange cost is counted by the newly
inserted edges alone. -/
theorem budget_iff_insertions {γ : Type} [DecidableEq (Sym2 γ)] {p q : List γ} {k : ℕ} (len : p.length=q.length) :
    AtMost k p q ↔ (edges q - edges p).card ≤ k := by
  constructor
  · rintro ⟨c,d,a,hp,hq,_,da⟩
    apply (Multiset.card_le_card (show edges q - edges p ≤ a from ?_)).trans da
    rw [Multiset.sub_le_iff_le_add',hp,hq]
    exact add_le_add_right (Multiset.le_add_right c d) a
  · intro bound
    let c := edges q - (edges q - edges p)
    have left : c ≤ edges p := by
      rw [Multiset.le_iff_count]
      intro f
      simp only [c,Multiset.count_sub]
      omega
    have ep : edges p=c+(edges p-c) := by rw [add_comm,Multiset.sub_add_cancel left]
    have eq : edges q=c+(edges q-edges p) := (Multiset.sub_add_cancel (Multiset.sub_le_self ..)).symm
    refine ⟨c,_,_,ep,eq,?_,bound⟩
    have L := congrArg Multiset.card ep
    have R := congrArg Multiset.card eq
    simp only [Multiset.card_add] at L R
    have same : (edges p).card=(edges q).card := by rw [edges_card,edges_card,len]
    omega

/-- Filtering an arbitrary simple path down to old--old edges gives exactly
the ordinary edges of its projection, with no conditions on the ends. -/
private theorem ordinary_projection (model : Subdivided μ raw) (p : List (Tag α β))
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw x y=true)) :
    (edges p).filterMap forget=ordinary μ (edges (project p)) := by
  cases p with
  | nil => rfl
  | cons x t =>
    cases t with
    | nil => cases x <;> rfl
    | cons y t =>
      have nod := List.nodup_cons.mp nd
      have leg := List.chain'_cons.mp legal
      have step := ordinary_projection model (y::t) nod.2 leg.2
      cases x with
      | inr x =>
        cases y <;> simpa [edges,fmap_add,fmap_singleton,forget,project,old?] using step
      | inl x =>
        cases y with
        | inl y =>
          have none := model.ordinary x y leg.1
          simpa [edges,fmap_add,fmap_singleton,forget,project,old?,ordinary,none,Multiset.filter_add] using step
        | inr m =>
          cases t with
          | nil => rfl
          | cons z zs =>
            cases z with
            | inr n =>
              have no := (List.chain'_cons.mp leg.2).1
              rw [model.independent] at no
              contradiction
            | inl z =>
              have ne : x≠z := fun eqv => nod.1 (by simp [eqv])
              have tag := model.through x m z ne leg.1 (List.chain'_cons.mp leg.2).1
              simpa [edges,fmap_add,fmap_singleton,forget,project,old?,ordinary,tag,Multiset.filter_add] using step
termination_by p.length

private theorem forget_old (f : Sym2 α) : forget (oldEdge (β:=β) f)=some f := by
  induction f using Sym2.inductionOn with | _ u v => rfl

private theorem forget_fiber {t : Sym2 (Tag α β)} {f : Sym2 α} (hit : forget t=some f) : t=oldEdge f := by
  induction t using Sym2.inductionOn with | _ x y =>
    cases x with
    | inr => cases y <;> contradiction
    | inl x =>
      cases y with
      | inr => contradiction
      | inl y => exact congrArg oldEdge (Option.some.inj hit)

private theorem ordinary_old (model : Subdivided μ raw) (p : List (Tag α β))
    (nd : p.Nodup) (legal : p.Chain' (fun x y => raw x y=true)) (f : Sym2 α) :
    oldEdge f∈edges p ↔ f∈ordinary μ (edges (project p)) := by
  rw [←ordinary_projection model p nd legal,Multiset.mem_filterMap]
  exact ⟨fun mem => ⟨_,mem,forget_old f⟩,fun ⟨_,mem,hit⟩ => forget_fiber hit ▸ mem⟩

namespace HoleGraph
open private must_use raw_adj from HoleProjection
open private project_nodup from HoleCoverage
variable {V : Type} (G : SimpleGraph V) (h : V)

/-- Suppressing the neighbours of the hole preserves the precise exchange
budget even when either end of the target is a subdivision vertex. -/
theorem spanning_exchange_iff [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀v,G.degree v=3) (large : 5≤G.egirth)
    {p q : List (Tag (Old G h) (New G h))} {k : ℕ}
    (np : p.Nodup) (lp : p.Chain' (fun a b => HoleGraph.raw G h a b=true))
    (span : ∀ v,v∈p) {a z : Old G h} (first : p.head?=some (.inl a))
    (last : p.getLast?=some (.inl z)) (perm : p.Perm q)
    (lq : q.Chain' (fun a b => HoleGraph.raw G h a b=true)) :
    AtMost k p q ↔ AtMost k (project p) (project q) := by
  classical
  have modl := model G h large
  have nq := perm.nodup_iff.mp np
  have pc := recover modl np lp first last
  have touched : Covers (mark G h) (project p) := covers_of_tags (unique_mark G h cubic)
    (fun m => by rw [pc]; exact span (.inr m))
  have all (x : Old G h) (m : New G h) (adj : G.Adj x.val m.val) :
      s(Sum.inr m,Sum.inl x) ∈ edges p := by
    rw [←pc]
    exact must_use large cubic _ (by rw [pc]; exact span _) adj
  have sym (a b) (ab : raw G h a b=true) : raw G h b a=true := raw_adj.mpr (raw_adj.mp ab).symm
  have onlyOld (t : Sym2 (Tag (Old G h) (New G h))) (inside : t∈edges q) (none : forget t=none) :
      t∈edges p := by
    induction t using Sym2.inductionOn with | _ x y =>
      have adj := raw_adj.mp (uses_legal sym lq inside)
      cases x with
      | inl x =>
        cases y with
        | inl y => contradiction
        | inr m => rw [Sym2.eq_swap]; exact all x m adj
      | inr m =>
        cases y with
        | inl y => exact all y m adj.symm
        | inr n =>
          have edge := raw_adj.mpr adj
          rw [modl.independent] at edge
          contradiction
  have eq : edges q - edges p = (edges (project q) - edges (project p)).map (oldEdge (β:=New G h)) := by
    have rawnd := edges_nodup nq
    have cnd := edges_nodup (project_nodup q nq)
    have inj : Function.Injective (oldEdge (α:=Old G h) (β:=New G h)) := by
      intro f j same
      have eq := congrArg forget same
      exact Option.some.inj (by simpa only [forget_old] using eq)
    apply (Multiset.Nodup.ext (Multiset.nodup_of_le (Multiset.sub_le_self ..) rawnd)
      (Multiset.Nodup.map inj (Multiset.nodup_of_le (Multiset.sub_le_self ..) cnd))).mpr
    intro t
    rw [Multiset.mem_sub_of_nodup rawnd,Multiset.mem_map]
    constructor
    · rintro ⟨inQ,outP⟩
      cases hit : forget t with
      | none => exact (outP (onlyOld t inQ hit)).elim
      | some f =>
        obtain rfl := forget_fiber hit
        have rq := Multiset.mem_filter.mp ((ordinary_old modl q nq lq f).mp inQ)
        refine ⟨f,(Multiset.mem_sub_of_nodup cnd).mpr ⟨rq.1,?_⟩,rfl⟩
        intro mem
        exact outP ((ordinary_old modl p np lp f).mpr (Multiset.mem_filter.mpr ⟨mem,rq.2⟩))
    · rintro ⟨f,mem,rfl⟩
      obtain ⟨iq,op⟩ := (Multiset.mem_sub_of_nodup cnd).mp mem
      have free : ¬ (mark G h f).isSome=true := fun marked => op (touched f marked)
      exact ⟨(ordinary_old modl q nq lq f).mpr (Multiset.mem_filter.mpr ⟨iq,free⟩),
        fun ip => op (Multiset.mem_filter.mp ((ordinary_old modl p np lp f).mp ip)).1⟩
  have len : (project p).length=(project q).length := (perm.filterMap old?).length_eq
  rw [budget_iff_insertions perm.length_eq,budget_iff_insertions len,eq,Multiset.card_map]

end HoleGraph
end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.HoleGraph.spanning_exchange_iff
