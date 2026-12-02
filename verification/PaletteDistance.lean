import ExchangeAfter
import HaarFamily
import LadderDegree

namespace CubicTrap.PaletteDistance
open Posa PosaExchange Alternating SharpRepair

variable {α : Type}

/-- Number of endpoints of an order in the marked vertex set. -/
def tips (s : α → Bool) (p : List α) : Nat :=
  (p.head?.map (fun x => (s x).toNat)).getD 0 +
    (p.getLast?.map (fun x => (s x).toNat)).getD 0

private def internal (s : α → Bool) : Sym2 α → Bool :=
  Sym2.lift ⟨fun x y => s x && s y, fun _ _ => Bool.and_comm ..⟩

private def crossing (s : α → Bool) : Sym2 α → Bool :=
  Sym2.lift ⟨fun x y => xor (s x) (s y), fun _ _ => Bool.xor_comm ..⟩

/-- Number of used path edges with both ends in the marked set. -/
def internalCount (s : α → Bool) (p : List α) : Nat :=
  (edges p).countP (fun a => internal s a = true)

private def boundaryCount (s : α → Bool) (p : List α) : Nat :=
  (edges p).countP (fun a => crossing s a = true)

private theorem single (f : Sym2 α → Bool) (x y : α) :
    ({s(x,y)} : Multiset (Sym2 α)).countP (fun a => f a = true) = (f s(x,y)).toNat := by
  change (s(x,y) ::ₘ 0).countP _ = _
  rw [Multiset.countP_cons]
  cases h : f s(x,y) <;> simp [h]

private theorem accounting (s : α → Bool) : ∀ p : List α,
    2 * internalCount s p + boundaryCount s p + tips s p = 2 * (p.map (fun x => (s x).toNat)).sum
  | [] => by simp [internalCount,boundaryCount,tips,edges]
  | [x] => by cases hx : s x <;> simp [internalCount,boundaryCount,tips,edges,hx]
  | x :: y :: ys => by
    have ih := accounting s (y :: ys)
    simp only [internalCount,boundaryCount,tips,edges,List.head?_cons,List.getLast?_cons_cons,
      List.map_cons,List.sum_cons,Option.map_some,Option.getD_some,
      Multiset.countP_add,single] at ⊢
    simp only [internalCount,boundaryCount,tips,List.head?_cons,List.map_cons,List.sum_cons,
      Option.map_some,Option.getD_some] at ih
    have hi : internal s s(x,y) = (s x && s y) := rfl
    have hc : crossing s s(x,y) = xor (s x) (s y) := rfl
    rw [hi,hc]
    cases hx : s x <;> cases hy : s y <;> simp [hx,hy] at ih ⊢ <;> omega

private theorem boundary_exchange (s : α → Bool) {k : Nat} {p q : List α}
    (budget : AtMost k p q) : boundaryCount s q ≤ boundaryCount s p + k := by
  rcases budget with ⟨c,a,b,hp,hq,_,hb⟩
  simp only [boundaryCount,hp,hq,Multiset.countP_add]
  have h := Multiset.countP_le_card (fun t => crossing s t = true) b
  omega

/-- On fixed support, reducing the number of internal edges changes the number of
edge incidences in the cut. Every deletion or insertion budget bounds that change. -/
theorem internal_edge_distance (s : α → Bool) {k : Nat} {p q : List α}
    (perm : p.Perm q) (budget : AtMost k p q) :
    2 * internalCount s p + tips s p ≤ 2 * internalCount s q + tips s q + k := by
  have a := accounting s p
  have b := accounting s q
  rw [(perm.map (fun x => (s x).toNat)).sum_eq] at a
  have bound := boundary_exchange s budget
  omega

/-- A path reaching a marked-edge-free order under rotations around a single
exchange must pay at least twice the initial internal edge count, up to its tips. -/
theorem omission_protocol {e : α → α → Bool} (s : α → Bool) {a b k : Nat}
    {p u v q : List α} (pre : Rotations e a p u) (perm : u.Perm v)
    (exchange : AtMost k u v) (post : Rotations e b v q) (empty : internalCount s q = 0) :
    2 * internalCount s p + tips s p ≤ a + k + b + 2 := by
  have cost := budget_trans (budget_trans pre.budget exchange) post.budget
  have h := internal_edge_distance s ((reach_perm pre.reach).symm.trans
    (perm.trans (reach_perm post.reach).symm)) cost
  have ends : tips s q ≤ 2 := by
    unfold tips
    cases q.head? with
    | none => cases q.getLast? with
      | none => simp
      | some z => cases hz : s z <;> simp [hz]
    | some x => cases q.getLast? with
      | none => cases hx : s x <;> simp [hx]
      | some z => cases hx : s x <;> cases hz : s z <;> simp [hx,hz]
  omega

/-- A colour class induces only its matching edges in every prime dihedrant.
The equivalence holds for any legal order on the graph. -/
theorem colour_omitted_iff {p : Nat} (r : ZMod p) (c : Fin 5) (q : List (HaarPentagon.Vertex p))
    (law : q.Chain' (fun x y => HaarPentagon.adj r x y=true)) :
    internalCount (fun x : HaarPentagon.Vertex p => decide (x.2 = c)) q = 0 ↔
    ∀x : HaarPentagon.Vertex p, x.2=c → ¬Uses q x (HaarPentagon.mate r x) := by
  unfold internalCount
  rw [Multiset.countP_eq_zero]
  constructor
  · intro clean x xc used
    apply clean _ used
    change (decide (x.2 = c) && decide (x.2 = c)) = true
    simp [xc]
  · intro clean ef
    refine Sym2.inductionOn ef ?_
    intro x y used active
    change (decide (x.2 = c) && decide (y.2 = c)) = true at active
    obtain ⟨xc,yc⟩ := Bool.and_eq_true_iff.mp active
    have xx := of_decide_eq_true xc
    have yy := of_decide_eq_true yc
    have hit := uses_legal (HaarPentagon.frame r).symm law used
    rcases (HaarPentagon.graph_adj r x y).mp hit with mat | ⟨_,h|h⟩
    · exact clean x xx (mat ▸ used)
    · exact (show ∀ i : Fin 5,i ≠ i+1 by decide) c (by simpa only [xx,yy] using h)
    · exact (show ∀ i : Fin 5,i ≠ i+1 by decide) c (by simpa only [xx,yy] using h)

end CubicTrap.PaletteDistance
#print axioms CubicTrap.PaletteDistance.omission_protocol
