import FrontGain
import Mathlib.Tactic

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair
open scoped Classical

/-- A cyclic labelling of a pentagon factor and its complementary matching. -/
structure Frame (α ι : Type) (e : α → α → Bool) where
  coord : α ≃ ι × Fin 5
  mate : α → α
  invol : Function.Involutive mate
  outside : ∀ x, (coord (mate x)).1 ≠ (coord x).1
  adj : ∀ x y, e x y = true ↔ y = mate x ∨ ((coord x).1 = (coord y).1 ∧
    ((coord y).2 = (coord x).2+1 ∨ (coord x).2 = (coord y).2+1))

variable {α ι : Type} {e : α → α → Bool}
variable (g : Frame α ι e)

include g in
theorem Frame.symm (x y : α) (h : e x y = true) : e y x = true := by
  rw [g.adj] at h ⊢
  rcases h with rfl|⟨a,b⟩
  · exact Or.inl (g.invol _).symm
  · exact Or.inr ⟨a.symm,b.symm⟩

def Frame.rim (i : ι) (j : Fin 5) : Sym2 α := s(g.coord.symm (i,j), g.coord.symm (i,j+1))

private theorem rim_inj {i k : ι} {j l : Fin 5} :
    g.rim i j = g.rim k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,h'⟩
    · exact ⟨congrArg Prod.fst (g.coord.symm.injective h),congrArg Prod.snd (g.coord.symm.injective h)⟩
    · have h1 := congrArg Prod.snd (g.coord.symm.injective h)
      have h2 := congrArg Prod.snd (g.coord.symm.injective h')
      exact (show ∀ a b : Fin 5, a = b+1 → a+1 = b → False by decide) j l h1 h2 |>.elim
  · rintro ⟨rfl,rfl⟩; rfl

private def tone (j t : Fin 5) : ℤ := if t=j ∨ t=j+1 ∨ t=j+3 then 1 else -1

private theorem tone_sum : ∀ j t : Fin 5, tone j t + tone j (t+1) = if t=j then 2 else 0 := by decide

private noncomputable def field (i : ι) (j : Fin 5) (x : α) : ℤ :=
  if (g.coord x).1 = i then tone j (g.coord x).2 else 0

private theorem field_rim (i k : ι) (j t : Fin 5) :
    edgeWeight (field g i j) (g.rim k t) = if g.rim k t = g.rim i j then 2 else 0 := by
  simp only [rim_inj]
  simp only [Frame.rim,edgeWeight_pair,field,Equiv.apply_symm_apply]
  by_cases h : k=i
  · simp [h,tone_sum]
  · simp [h]

def marked (m : α → α) : Sym2 α → Prop :=
  Sym2.lift ⟨fun a b => m a = b ∨ m b = a,fun _ _ => propext or_comm⟩

theorem marked_pair (m : α → α) (hi : Function.Involutive m) (x y : α) :
    marked m s(x,y) ↔ m x = y := by
  change m x = y ∨ m y = x ↔ m x = y
  exact ⟨fun h => h.elim id (fun he => he ▸ hi y),Or.inl⟩

noncomputable def matchingEdges (m : α → α) (p : List α) : Multiset (Sym2 α) :=
  (edges p).filter (marked m)

private theorem rim_not_marked (i : ι) (j : Fin 5) : ¬ marked g.mate (g.rim i j) := by
  change ¬ marked g.mate s(_,_)
  rw [marked_pair _ g.invol]
  intro he
  have h := g.outside (g.coord.symm (i,j))
  simp only [he,Equiv.apply_symm_apply] at h
  exact h rfl

private theorem edge_kind {x y : α} (h : e x y = true) :
  marked g.mate s(x,y) ∨ ∃ i j, s(x,y) = g.rim i j := by
  rcases (g.adj x y).mp h with he|⟨hb,hr⟩
  · exact Or.inl ((marked_pair _ g.invol x y).mpr he.symm)
  right
  obtain ⟨⟨i,j⟩,rfl⟩ := g.coord.symm.surjective x
  obtain ⟨⟨k,t⟩,rfl⟩ := g.coord.symm.surjective y
  simp only [Equiv.apply_symm_apply] at hb hr
  subst k
  rcases hr with rfl|rfl
  · exact ⟨i,j,rfl⟩
  · exact ⟨i,t,Sym2.eq_swap⟩

private theorem kinds {p : List α} (hp : p.Chain' (fun x y => e x y = true))
    {u : Sym2 α} (hu : u ∈ edges p) : marked g.mate u ∨ ∃ i j, u = g.rim i j := by
  induction u with
  | h x y => exact edge_kind g (uses_legal g.symm hp hu)

private theorem split_weight (w : Sym2 α → ℤ) (f : Sym2 α → Prop) (a : Sym2 α)
    (es : Multiset (Sym2 α)) (hn : ¬f a)
    (h : ∀ u ∈ es, ¬ f u → w u = if u=a then 2 else 0) :
    (es.map w).sum = ((es.filter f).map w).sum + 2*(es.count a : ℤ) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp
  | cons u es ih =>
    have base := ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    have hu := h u (Multiset.mem_cons_self _ _)
    by_cases hf : f u
    · have he : u ≠ a := fun he => hn (he ▸ hf)
      simp [Multiset.filter_cons_of_pos,hf,Multiset.count_cons,he,Ne.symm he,base,add_assoc]
    · rw [Multiset.filter_cons_of_neg _ hf,Multiset.map_cons,Multiset.sum_cons,Multiset.count_cons]
      rw [hu hf,base]
      by_cases eq : u=a
      · simp [eq,eq_comm]; omega
      · simp [eq,Ne.symm eq]

open private PosaExchange.incidence from PositionalBound
open private CubicTrap.Alternating.first_uses from LadderDegree

/-- Each rim multiplicity is fixed by the used matching edges, path multiset
and ordered endpoints. The calculation also holds for walks with repetitions. -/
theorem rim_count_rigid {p q : List α} (lp : p.Chain' (fun x y => e x y = true))
    (lq : q.Chain' (fun x y => e x y = true)) (same : p.Perm q)
    (head : p.head?=q.head?) (last : p.getLast?=q.getLast?)
    (match_eq : matchingEdges g.mate p = matchingEdges g.mate q) (i : ι) (j : Fin 5) :
    (edges p).count (g.rim i j) = (edges q).count (g.rim i j) := by
  classical
  let w := field g i j
  have split {r : List α} (lr : r.Chain' (fun x y => e x y = true)) :
      ((edges r).map (edgeWeight w)).sum =
      ((matchingEdges g.mate r).map (edgeWeight w)).sum + 2*((edges r).count (g.rim i j) : ℤ) := by
    apply split_weight _ _ _ _ (rim_not_marked g i j)
    intro u hu no
    obtain ⟨k,t,rfl⟩ := (kinds g lr hu).resolve_left no
    exact field_rim g i k j t
  have hp := PosaExchange.incidence w p
  have hq := PosaExchange.incidence w q
  have equalEnds : ends w p = ends w q := by simp only [ends,head,last]
  rw [split lp,equalEnds,match_eq,(same.map w).sum_eq] at hp
  rw [split lq] at hq
  omega

private theorem edges_of_signature {p q : List α} (lp : p.Chain' (fun x y => e x y = true))
    (lq : q.Chain' (fun x y => e x y = true)) (same : p.Perm q)
    (head : p.head?=q.head?) (last : p.getLast?=q.getLast?)
    (match_eq : matchingEdges g.mate p = matchingEdges g.mate q) : edges p = edges q := by
  classical
  apply Multiset.ext.mpr
  intro u
  by_cases hm : marked g.mate u
  · simpa [matchingEdges,Multiset.count_filter,hm] using congrArg (Multiset.count u) match_eq
  by_cases rim : ∃ i j, u = g.rim i j
  · obtain ⟨i,j,rfl⟩ := rim
    exact rim_count_rigid g lp lq same head last match_eq i j
  · have absent {l : List α} (hl : l.Chain' (fun x y => e x y = true)) : u ∉ edges l :=
      fun h => (kinds g hl h).elim hm rim
    simp [Multiset.count_eq_zero.mpr (absent lp),Multiset.count_eq_zero.mpr (absent lq)]

private theorem list_of_edges {p q : List α} (pn : p.Nodup) (qn : q.Nodup)
    (same : p.Perm q) (head : p.head?=q.head?) (eqv : edges p=edges q) : p=q := by
  cases p with
  | nil => simpa using same
  | cons a p =>
    cases q with
    | nil => simp at same
    | cons b q =>
      simp only [List.head?_cons,Option.some.injEq] at head
      subst b
      congr 1
      have rest := same.cons_inv
      cases p with
      | nil => simpa using rest
      | cons b p =>
        cases q with
        | nil => simp at rest
        | cons c q =>
          have hence : Uses (a::c::q) a b := by
            unfold Uses; rw [←eqv]; exact Multiset.mem_add.mpr (.inl (by simp))
          rw [CubicTrap.Alternating.first_uses (List.nodup_cons.mp qn).1] at hence
          cases Option.some.inj hence
          apply list_of_edges (List.nodup_cons.mp pn).2 (List.nodup_cons.mp qn).2 rest rfl
          exact add_left_cancel eqv
termination_by p.length

theorem path_rigidity {p q : List α} (pn : p.Nodup) (qn : q.Nodup)
    (lp : p.Chain' (fun x y => e x y = true)) (lq : q.Chain' (fun x y => e x y = true))
    (same : p.Perm q) (head : p.head? = q.head?) (last : p.getLast? = q.getLast?)
    (match_eq : matchingEdges g.mate p = matchingEdges g.mate q) : p=q :=
  list_of_edges pn qn same head (edges_of_signature g lp lq same head last match_eq)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.path_rigidity
