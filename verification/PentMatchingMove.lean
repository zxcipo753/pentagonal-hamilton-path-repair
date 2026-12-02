import PentagonRigidity
import PentRootMoves

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

open private CubicTrap.Alternating.join_edges from ExchangeAfter
open private CubicTrap.Alternating.pair_mem from LadderLocal

/-- The two undirected edges that change in an individual right rotation. -/
theorem right_change {p q : List α} (rot : q ∈ rightMoves e p) :
    p.head? = q.head? ∧ (p=q ∨ ∃ x z y, p.getLast? = some z ∧ q.getLast? = some y ∧
    e z x = true ∧ Uses p x y ∧ edges p + {s(x,z)} = edges q + {s(x,y)}) := by
  unfold rightMoves at rot
  split at rot
  · simp at rot
  next z head =>
    obtain ⟨l,x,r,rfl,hx,rfl⟩ := turnsFrom_iff.mp rot
    constructor
    · cases l <;> rfl
    cases r with
    | nil => exact Or.inl rfl
    | cons y ys =>
      right
      have pivot : Pivot e (l ++ x::y::ys) z x y (l ++ x::(y::ys).reverse) :=
        ⟨head,hx,l,ys,rfl,rfl⟩
      exact ⟨x,z,y,head,pivot.last,hx,CubicTrap.Alternating.pair_mem l x y ys,pivot.balance⟩

theorem matching_card (m : α → α) (p : List α) : (matchingEdges m p).card = matchCount m p := by
  unfold matchCount matchingEdges
  rw [Multiset.countP_eq_card_filter]
  rfl

theorem matching_reverse (m : α → α) (p : List α) :
    matchingEdges m p.reverse = matchingEdges m p := by simp [matchingEdges,reverse_edges]

def Frame.block (g : Frame α ι e) (x : α) := (g.coord x).1


/-- A right rotation acts on the quotient by staying in its pentagon, entering
the block of the old endpoint's mate, or leaving the block of the new
endpoint's mate. In the last two cases exactly one matching edge changes. -/
theorem pivot_trichotomy (g : Frame α ι e) {p q : List α} {z x y : α}
    (legal : p.Chain' (fun x y => e x y = true)) (pivot : Pivot e p z x y q) :
    (g.block z = g.block y ∧ matchingEdges g.mate p = matchingEdges g.mate q) ∨
    (x = g.mate z ∧ g.block y = g.block (g.mate z) ∧ matchingEdges g.mate q = matchingEdges g.mate p + {s(z,g.mate z)}) ∨
    (x = g.mate y ∧ g.block z = g.block (g.mate y) ∧ matchingEdges g.mate p = matchingEdges g.mate q + {s(y,g.mate y)}) := by
  classical
  have ex := pivot.2.1
  have bal := pivot.balance
  have used : Uses p x y := by
    obtain ⟨_,_,l,t,rfl,_⟩ := pivot
    exact CubicTrap.Alternating.pair_mem l x y t
  have fb := congrArg (Multiset.filter (marked g.mate)) bal
  simp only [Multiset.filter_add,Multiset.filter_singleton] at fb
  change matchingEdges g.mate p + _ = matchingEdges g.mate q + _ at fb
  have rim {u} (eu : e x u = true) (hn : ¬ marked g.mate s(x,u)) : g.block x = g.block u :=
    ((g.adj _ _).mp eu).resolve_left (fun h => hn ((marked_pair _ g.invol ..).mpr h.symm)) |>.1
  by_cases az : marked g.mate s(x,z) <;> by_cases ay : marked g.mate s(x,y)
  · have eqzy := ((marked_pair _ g.invol x z).mp az).symm.trans ((marked_pair _ g.invol x y).mp ay)
    subst y
    exact Or.inl ⟨rfl,add_right_cancel fb⟩
  · have mx := (marked_pair _ g.invol x z).mp az
    have xm : x = g.mate z := by rw [←mx,g.invol]
    have br := (rim (uses_legal g.symm legal used) ay).symm
    simp only [az,ay,if_true,if_false,Multiset.empty_eq_zero,add_zero] at fb
    refine Or.inr (Or.inl ⟨xm,br.trans (congrArg _ xm),?_⟩)
    rw [←xm,show s(z,x) = s(x,z) from Sym2.eq_swap]; exact fb.symm
  · have mx := (marked_pair _ g.invol x y).mp ay
    have xm : x = g.mate y := by rw [←mx,g.invol]
    have br := (rim (g.symm _ _ ex) az).symm
    simp only [az,ay,if_true,if_false,Multiset.empty_eq_zero,add_zero] at fb
    refine Or.inr (Or.inr ⟨xm,br.trans (congrArg _ xm),?_⟩)
    rw [←xm,show s(y,x) = s(x,y) from Sym2.eq_swap]; exact fb
  · exact Or.inl ⟨(rim (g.symm _ _ ex) az).symm.trans (rim (uses_legal g.symm legal used) ay),
      by simpa only [if_neg az,if_neg ay,Multiset.empty_eq_zero,add_zero] using fb⟩

theorem Frame.loopless (g : Frame α ι e) (x : α) : e x x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (g.adj x x).mp h with eqv|⟨_,bad⟩
  · exact g.outside x (congrArg g.block eqv.symm)
  · exact (show ∀ j : Fin 5, j ≠ j+1 by decide) _ (bad.elim id id)

theorem right_trichotomy (g : Frame α ι e) {p q : List α} {z y : α}
    (legal : p.Chain' (fun x y => e x y = true)) (rot : q ∈ rightMoves e p)
    (lastp : p.getLast? = some z) (lastq : q.getLast? = some y) :
    (g.block z = g.block y ∧ matchingEdges g.mate p = matchingEdges g.mate q) ∨
    (g.block y = g.block (g.mate z) ∧ matchingEdges g.mate q = matchingEdges g.mate p + {s(z,g.mate z)}) ∨
    (g.block z = g.block (g.mate y) ∧ matchingEdges g.mate p = matchingEdges g.mate q + {s(y,g.mate y)}) := by
  obtain ⟨_,_,h⟩ := move_data lastp (g.loopless z) rot
  cases Option.some.inj (lastq.symm.trans h.last)
  rcases pivot_trichotomy g legal h with h|h|h
  · exact .inl h
  · exact .inr (.inl h.2)
  · exact .inr (.inr h.2)

theorem edges_nodup : ∀ {p : List α}, p.Nodup → (edges p).Nodup
  | [],_ => by simp [edges]
  | [_],_ => by simp [edges]
  | a::b::t,hd => by
    rw [edges,Multiset.singleton_add,Multiset.nodup_cons]
    exact ⟨fun mem => (List.nodup_cons.mp hd).1 (uses_mem (show Uses (b::t) a b from mem)),
      edges_nodup (List.nodup_cons.mp hd).2⟩

theorem gain_fresh {p q : List α} {m : α → α} {port : Sym2 α}
    (nd : q.Nodup) (gain : matchingEdges m q = matchingEdges m p + {port}) :
    port ∉ matchingEdges m p := by
  classical
  have h : (matchingEdges m q).Nodup := (edges_nodup nd).filter _
  rw [gain,add_comm,Multiset.singleton_add,Multiset.nodup_cons] at h
  exact h.1

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.right_trichotomy
