import HoleExchange
import HoleSealed

namespace CubicTrap.HoleSubdivision
open SharpRepair PosaExchange Alternating
open private pieces_edges render parts from HoleExchange
open private CubicTrap.Alternating.join_edges from ExchangeAfter
variable {α β : Type} {μ : Sym2 α → Option β}

private theorem budget_with_caps {p q : List α} {target : List (Tag α β)} {k : ℕ}
    {lost : Multiset (Sym2 α)} {kept removed : Multiset (Sym2 (Tag α β))}
    (sig : marked μ (edges p) = marked μ (edges q) + lost)
    (split : lost.bind (pieces μ) = kept+removed)
    (size : removed.card=lost.card) (caps : edges target = edges (expand μ q) + kept)
    (cost : AtMost k p q) : AtMost k (expand μ p) target := by
  obtain ⟨c,d,a,hp,hq,hd,ha⟩ := cost
  refine ⟨(marked μ (edges q)).bind (pieces μ) + (ordinary μ c).map oldEdge + kept,
    (ordinary μ d).map oldEdge + removed,(ordinary μ a).map oldEdge,?_,?_,?_,?_⟩
  · rw [pieces_edges,render,sig,Multiset.add_bind,split]
    simp only [ordinary,hp,Multiset.filter_add,Multiset.map_add]
    abel
  · rw [caps,pieces_edges,render]
    simp only [ordinary,hq,Multiset.filter_add,Multiset.map_add]
    abel
  · have count := congrArg Multiset.card sig
    rw [hp,hq] at count
    simp only [marked,Multiset.filter_add,Multiset.card_add] at count
    have orig := congrArg Multiset.card (parts μ d)
    simp only [marked,Multiset.card_add] at orig
    simp only [Multiset.card_add,Multiset.card_map,size]
    omega
  · simpa only [Multiset.card_map] using (Multiset.card_le_card (Multiset.filter_le ..)).trans ha

private theorem tailcap {p : List (Tag α β)} {a : Tag α β} (last : p.getLast?=some a) (m : β) :
    edges (p++[Sum.inr m]) = edges p + {s(a,Sum.inr m)} := by
  simpa only [edges,add_zero] using CubicTrap.Alternating.join_edges last
    (show [Sum.inr m].head?=some (Sum.inr m : Tag α β) from rfl)

/-- If a core exchange cuts one marked edge and leaves one of its endpoints
at the new right end, appending its subdivider preserves the budget. -/
theorem one_terminal_swap {p q : List α} {a b : α} {m : β} {k : ℕ}
    (sig : marked μ (edges p)=marked μ (edges q)+{s(a,b)})
    (label : μ s(a,b)=some m) (last : q.getLast?=some a) (cost : AtMost k p q) :
    AtMost k (expand μ p) (expand μ q++[Sum.inr m]) := by
  have last' := expand_last μ q
  rw [last] at last'
  apply budget_with_caps (kept:={s(Sum.inl a,Sum.inr m)}) (removed:={s(Sum.inl b,Sum.inr m)})
    sig _ (by simp) (tailcap last' m) cost
  simp [pieces,label,halves]

/-- If both cut edges are marked, the two missing subdividers can be
assigned to opposite endpoints of the new ordering, again at the same budget. -/
theorem two_terminal_swap {p q : List α} {a b c d : α} {m n : β} {k : ℕ}
    (sig : marked μ (edges p)=marked μ (edges q)+({s(a,b)}+{s(c,d)}))
    (lab₁ : μ s(a,b)=some m) (lab₂ : μ s(c,d)=some n)
    (first : q.head?=some a) (last : q.getLast?=some c) (cost : AtMost k p q) :
    AtMost k (expand μ p) (Sum.inr m :: (expand μ q++[Sum.inr n])) := by
  have last' := expand_last μ q
  rw [last] at last'
  obtain ⟨qs,rfl⟩ := List.head?_eq_some_iff.mp first
  obtain ⟨rs,hr⟩ : ∃ rs, expand μ (a::qs)=Sum.inl a::rs := by
    cases qs <;> exact ⟨_,rfl⟩
  let kept : Multiset (Sym2 (Tag α β)) := {s(Sum.inl a,Sum.inr m)} + {s(Sum.inl c,Sum.inr n)}
  let removed : Multiset (Sym2 (Tag α β)) := {s(Sum.inl b,Sum.inr m)} + {s(Sum.inl d,Sum.inr n)}
  apply budget_with_caps (kept:=kept) (removed:=removed) sig _ (by simp [removed]) _ cost
  · rw [Multiset.add_bind,Multiset.singleton_bind,Multiset.singleton_bind]
    change (match μ s(a,b) with | none => {oldEdge s(a,b)} | some i => halves a b i) +
      (match μ s(c,d) with | none => {oldEdge s(c,d)} | some i => halves c d i) = _
    rw [lab₁,lab₂]
    dsimp only [halves,kept,removed]
    exact add_add_add_comm ..
  · have right := tailcap last' n
    rw [hr] at right ⊢
    change {s(Sum.inr m,Sum.inl a)}+edges ((Sum.inl a::rs)++[Sum.inr n])=_
    rw [right,show s(Sum.inr m,Sum.inl a)=s(Sum.inl a,Sum.inr m) from Sym2.eq_swap]
    dsimp only [kept]
    abel

end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.one_terminal_swap
#print axioms CubicTrap.HoleSubdivision.two_terminal_swap
