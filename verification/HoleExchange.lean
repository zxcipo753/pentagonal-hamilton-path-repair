import HoleSubdivision
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter

namespace CubicTrap.HoleSubdivision
open PosaExchange SharpRepair Alternating
variable {α β : Type} (μ : Sym2 α → Option β)
open scoped Classical

def oldEdge : Sym2 α → Sym2 (Tag α β) := Sym2.map Sum.inl

def halves (x y : α) (m : β) : Multiset (Sym2 (Tag α β)) :=
  {s(Sum.inl x,Sum.inr m)} + {s(Sum.inl y,Sum.inr m)}

def pieces : Sym2 α → Multiset (Sym2 (Tag α β)) := Sym2.lift
  ⟨fun x y => match μ s(x,y) with
    | none => {oldEdge s(x,y)}
    | some m => halves x y m,
   by
     intro x y
     dsimp only
     rw [show s(x,y)=s(y,x) from Sym2.eq_swap]
     cases μ s(y,x) <;> simp [halves,add_comm]⟩

def marked (s : Multiset (Sym2 α)) := s.filter (fun f => (μ f).isSome)

def ordinary (s : Multiset (Sym2 α)) := s.filter (fun f => ¬(μ f).isSome)

private theorem parts (s : Multiset (Sym2 α)) : marked μ s + ordinary μ s = s :=
  Multiset.filter_add_not _ _

private theorem pieces_edges (p : List α) :
    edges (expand μ p) = (edges p).bind (pieces μ) := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y ys =>
      obtain ⟨r,hr⟩ : ∃ r, expand μ (y::ys)=Sum.inl y::r := by
        cases ys <;> exact ⟨_,rfl⟩
      rw [hr] at ih
      change edges (Sum.inl x :: (link μ x y ++ expand μ (y::ys))) =
        ({s(x,y)} + edges (y::ys)).bind (pieces μ)
      rw [hr,Multiset.add_bind,Multiset.singleton_bind]
      cases h : μ s(x,y) with
      | none => simp [link,h,pieces,oldEdge,edges] at ih ⊢; exact ih
      | some m =>
        change edges (Sum.inl x :: (link μ x y ++ Sum.inl y::r)) =
          (match μ s(x,y) with | none => {oldEdge s(x,y)} | some m => halves x y m) + _
        simp [link,h,halves,edges,←ih,Sym2.eq_swap,Multiset.cons_swap,add_assoc]

private theorem render (s : Multiset (Sym2 α)) :
    s.bind (pieces μ) = (marked μ s).bind (pieces μ) + (ordinary μ s).map oldEdge := by
  induction s using Multiset.induction_on with
  | empty => simp [marked,ordinary]
  | cons f s ih =>
    rw [←Multiset.singleton_add,Multiset.add_bind,Multiset.singleton_bind,ih]
    induction f using Sym2.inductionOn with | _ x y =>
      cases h : μ s(x,y) <;> simp [marked,ordinary,h,Multiset.filter_add,Multiset.filter_singleton,pieces,add_assoc,add_comm,add_left_comm]

/-- Retaining the same subdivided edges leaves the exchange budget unchanged
in the forward direction, even for a simultaneous swap. -/
theorem expand_budget {p q : List α} {k : ℕ} (sig : marked μ (edges p) = marked μ (edges q))
    (cost : AtMost k p q) : AtMost k (expand μ p) (expand μ q) := by
  obtain ⟨c,d,a,hp,hq,hd,ha⟩ := cost
  refine ⟨(marked μ (edges p)).bind (pieces μ) + (ordinary μ c).map oldEdge,
    (ordinary μ d).map oldEdge,(ordinary μ a).map oldEdge,?_,?_,?_,?_⟩
  · rw [pieces_edges,render]
    simp [ordinary,hp,Multiset.filter_add,add_assoc]
  · rw [pieces_edges,render,←sig]
    simp [ordinary,hq,Multiset.filter_add,add_assoc]
  · simpa only [Multiset.card_map] using (Multiset.card_le_card (Multiset.filter_le ..)).trans hd
  · simpa only [Multiset.card_map] using (Multiset.card_le_card (Multiset.filter_le ..)).trans ha

private def forget : Sym2 (Tag α β) → Option (Sym2 α) := Sym2.lift
  ⟨fun x y => match x,y with
    | .inl a,.inl b => some s(a,b)
    | _,_ => none,
   by intro x y; cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

private theorem fmap_add {σ τ : Type} (f : σ → Option τ) (a b : Multiset σ) :
    (a+b).filterMap f=a.filterMap f+b.filterMap f := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact congrArg (fun s : List τ => (s : Multiset τ)) (show (a++b).filterMap f = a.filterMap f ++ b.filterMap f from List.filterMap_append)

private theorem card_fmap {σ τ : Type} (f : σ → Option τ) (a : Multiset σ) :
    (a.filterMap f).card ≤ a.card := by
  induction a using Quotient.inductionOn with | _ a => exact List.length_filterMap_le ..

private theorem fmap_singleton {σ τ : Type} (f : σ → Option τ) (a : σ) :
    ({a} : Multiset σ).filterMap f=((f a).toList : Multiset τ) := by
  change (([a].filterMap f : List τ) : Multiset τ) = _
  cases h : f a <;> simp [h]

private theorem forget_pieces (s : Multiset (Sym2 α)) :
    (s.bind (pieces μ)).filterMap forget = ordinary μ s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons f s ih =>
    rw [←Multiset.singleton_add,Multiset.add_bind,Multiset.singleton_bind,fmap_add,ih]
    induction f using Sym2.inductionOn with | _ x y =>
      cases h : μ s(x,y) <;> simp [ordinary,Multiset.filter_add,Multiset.filter_singleton,pieces,halves,oldEdge,forget,h,fmap_add,fmap_singleton]

theorem budget_of_expand {p q : List α} {k : ℕ} (sig : marked μ (edges p) = marked μ (edges q))
    (cost : AtMost k (expand μ p) (expand μ q)) : AtMost k p q := by
  obtain ⟨c,d,a,hp,hq,hd,ha⟩ := cost
  have proj {u : List α} {t a : Multiset _} (h : edges (expand μ u) = t+a) :
      ordinary μ (edges u) = t.filterMap forget + a.filterMap forget := by
    rw [←forget_pieces,←pieces_edges,h,fmap_add]
  refine ⟨marked μ (edges p) + c.filterMap forget,d.filterMap forget,a.filterMap forget,
    ?_,?_,?_,?_⟩
  · rw [add_assoc,←proj hp,parts]
  · rw [sig,add_assoc,←proj hq,parts]
  · exact (card_fmap ..).trans hd
  · exact (card_fmap ..).trans ha

theorem exchange_iff {p q : List α} {k : ℕ} (sig : marked μ (edges p) = marked μ (edges q)) :
    AtMost k (expand μ p) (expand μ q) ↔ AtMost k p q :=
  ⟨budget_of_expand μ sig,expand_budget μ sig⟩

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.exchange_iff
