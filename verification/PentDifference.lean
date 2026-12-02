import FrontPivot
import Mathlib.Data.List.Permutation

namespace CubicTrap.ExchangeGeometry
open SharpRepair PosaExchange Alternating
variable {α : Type}

/-- The two endpoints of an unordered edge, counted with multiplicity. -/
private def endsOf : Sym2 α → Multiset α :=
  Sym2.lift ⟨fun u v => {u} + {v}, fun _ _ => add_comm ..⟩

private def incidences (s : Multiset (Sym2 α)) : Multiset α := (s.map endsOf).sum

/-- The two ends of an ordering, with the singleton endpoint counted twice. -/
def endBag (p : List α) : Multiset α :=
  (p.head?.toList : List α) + (p.getLast?.toList : Multiset α)

private theorem degree_identity : ∀ p : List α,
    incidences (edges p) + endBag p = (p : Multiset α) + (p : Multiset α)
  | [] => by simp [edges,incidences,endBag]
  | [x] => by rfl
  | x::y::t => by
    have ih := degree_identity (y::t)
    simp only [edges,incidences,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton] at ⊢
    change ({x}+{y}) + incidences (edges (y::t)) + ({x} + ((y::t).getLast?.toList : Multiset α)) =
      ({x} + (↑(y::t) : Multiset α)) + ({x} + (↑(y::t) : Multiset α))
    change incidences (edges (y::t)) + ({y} + ((y::t).getLast?.toList : Multiset α)) = _ at ih
    rw [show ({x} + {y} + incidences (edges (y :: t)) + ({x} + ((y :: t).getLast?.toList : Multiset α))) =
      {x} + {x} + (incidences (edges (y::t)) + ({y} + ((y::t).getLast?.toList : Multiset α))) by simp only [add_assoc,add_left_comm,add_comm], ih]
    simp only [add_assoc,add_left_comm,add_comm]

private theorem incidence_add (a b : Multiset (Sym2 α)) :
    incidences (a+b) = incidences a + incidences b := by
  simp [incidences]

private theorem incidence_balance {p q : List α} {c r b : Multiset (Sym2 α)}
    (perm : p.Perm q) (pr : edges p = c+r) (qb : edges q = c+b) :
    incidences r + endBag p = incidences b + endBag q := by
  have h := (degree_identity p).trans ((Multiset.coe_eq_coe.mpr perm) ▸ (degree_identity q).symm)
  rw [pr,qb,incidence_add,incidence_add,add_assoc,add_assoc] at h
  exact add_left_cancel h

/-- No two distinct vertices have two distinct common neighbours. -/
def SquareFree (E : α → α → Prop) : Prop :=
  ∀ a b c d, E a b → E b c → E c d → E d a → a = c ∨ b = d

private def LegalEdge (E : α → α → Prop) (f : Sym2 α) :=
  ∃ a b, f = s(a,b) ∧ E a b

private theorem edge_legal {E : α → α → Prop} : ∀ {p : List α}
    (_ : p.Chain' E) {f : Sym2 α} (_ : f ∈ edges p), LegalEdge E f
  | [], _, _, h => by simp [edges] at h
  | [_], _, _, h => by simp [edges] at h
  | a::b::t, h, f, hf => by
    rcases Multiset.mem_add.mp hf with he|he
    · exact ⟨a,b,Multiset.mem_singleton.mp he,(List.chain'_cons.mp h).1⟩
    · exact edge_legal (List.chain'_cons.mp h).2 he

private theorem pair_legal {E : α → α → Prop} (sy : Symmetric E) {a b}
    (h : LegalEdge E s(a,b)) : E a b := by
  obtain ⟨x,y,ef,adj⟩ := h
  rcases Sym2.eq_iff.mp ef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact adj
  · exact sy adj

private theorem pair_comm (x y : α) : ({x,y} : Multiset α) = {y,x} := Multiset.cons_swap x y 0

private theorem same_four (a b c d u v w t : α)
    (h : ([u,v,w,t] : List α).Perm [a,b,c,d]) :
    ({s(u,v),s(w,t)} : Multiset (Sym2 α)) = {s(a,b),s(c,d)} ∨
    ({s(u,v),s(w,t)} : Multiset (Sym2 α)) = {s(a,c),s(b,d)} ∨
    ({s(u,v),s(w,t)} : Multiset (Sym2 α)) = {s(a,d),s(b,c)} := by
  have h' := List.mem_permutations'.mpr h
  simp only [List.permutations',List.permutations'Aux,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at h'
  rcases h' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> simp only [Sym2.eq_swap,pair_comm,eq_self_iff_true,or_true,true_or]

private theorem no_cross {E : α → α → Prop} (sym : Symmetric E) (sq : SquareFree E)
  {a b c d} (ab : E a b) (cd : E c d) (ac : E a c) (bd : E b d) :
  ({s(a,b),s(c,d)} : Multiset (Sym2 α)) = {s(a,c),s(b,d)} := by
  rcases sq a b d c ab bd (sym cd) (sym ac) with rfl|rfl <;>
    simp only [Sym2.eq_swap,pair_comm,eq_self_iff_true,or_true,true_or]

/-- A two-edge change with unchanged unordered endpoints in a square-free
graph leaves the entire multiset of path edges unchanged. -/
theorem same_ends_same_edges {E : α → α → Prop} (sym : Symmetric E) (sq : SquareFree E)
    {p q : List α} (pp : p.Chain' E) (qq : q.Chain' E) (perm : p.Perm q)
    (budget : AtMost 2 p q) (fixed : endBag p = endBag q) : edges p = edges q := by
  obtain ⟨c,r,b,pr,qb,small,_⟩ := budget
  have balance := incidence_balance perm pr qb
  rw [fixed] at balance
  have ib := add_right_cancel balance
  have cr := congrArg Multiset.card pr
  have cb := congrArg Multiset.card qb
  simp only [edges_card,Multiset.card_add,perm.length_eq] at cr cb
  have eqcard : r.card = b.card := by omega
  suffices h : r = b by rw [pr,qb,h]
  have red {f} (hf : f ∈ r) : LegalEdge E f :=
    edge_legal pp (pr ▸ Multiset.mem_add.mpr (.inr hf))
  have blue {f} (hf : f ∈ b) : LegalEdge E f :=
    edge_legal qq (qb ▸ Multiset.mem_add.mpr (.inr hf))
  have cases : r.card = 0 ∨ r.card = 1 ∨ r.card = 2 := by omega
  rcases cases with h|h|h
  · exact (Multiset.card_eq_zero.mp h).trans (Multiset.card_eq_zero.mp (eqcard.symm.trans h)).symm
  · obtain ⟨e,rfl⟩ := Multiset.card_eq_one.mp h
    obtain ⟨f,rfl⟩ := Multiset.card_eq_one.mp (eqcard ▸ h)
    induction e using Sym2.inductionOn with | _ a b =>
      induction f using Sym2.inductionOn with | _ u v =>
        change (↑[a,b] : Multiset α) = ↑[u,v] at ib
        have h' := List.mem_permutations'.mpr (Multiset.coe_eq_coe.mp ib)
        simp only [List.permutations',List.permutations'Aux,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
          List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at h'
        rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Sym2.eq_swap]
  · obtain ⟨e,f,rfl⟩ := Multiset.card_eq_two.mp h
    obtain ⟨g,i,rfl⟩ := Multiset.card_eq_two.mp (eqcard ▸ h)
    induction e using Sym2.inductionOn with | _ a b =>
      induction f using Sym2.inductionOn with | _ c d =>
        induction g using Sym2.inductionOn with | _ u v =>
          induction i using Sym2.inductionOn with | _ w t =>
            change (↑[a,b,c,d] : Multiset α) = ↑[u,v,w,t] at ib
            have part := same_four a b c d u v w t (Multiset.coe_eq_coe.mp ib.symm)
            rcases part with he|he|he
            · exact he.symm
            · rw [he] at blue ⊢
              exact no_cross sym sq (pair_legal sym (red (by simp)))
                (pair_legal sym (red (by simp))) (pair_legal sym (blue (by simp)))
                (pair_legal sym (blue (by simp)))
            · rw [he] at blue ⊢
              have hcd : E c d := pair_legal sym (red (by simp))
              have hab : E a b := pair_legal sym (red (by simp))
              have had : E a d := pair_legal sym (blue (by simp))
              have hbc : E b c := pair_legal sym (blue (by simp))
              have hd := no_cross sym sq hab (sym hcd) had hbc
              simpa only [Sym2.eq_swap] using hd

#print axioms same_ends_same_edges

end CubicTrap.ExchangeGeometry
