import OccupiedSpine

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
variable {ι : Type}

/-- Every relation that contains each consecutive pair in an order
is a chain relation on that order. -/
theorem chain_of_edges {q : List ι} {rel : ι → ι → Prop}
    (ok : ∀x y,s(x,y)∈edges q → rel x y) : q.Chain' rel := by
  induction q with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y ys =>
      exact List.chain'_cons.mpr ⟨ok x y (by simp [edges]),
        ih (fun u v h=>ok u v (Multiset.mem_add.mpr (.inr h)))⟩

private theorem read_next {rel : ι → ι → Prop} (q : List ι) (path : q.Chain' rel) (k : ℕ)
    (bound : k+1<q.length) : rel q[k] q[k+1] := by
  induction q generalizing k with
  | nil => simp at bound
  | cons x xs ih =>
    cases xs with
    | nil => simp at bound
    | cons y ys =>
      cases k with
      | zero => exact (List.chain'_cons.mp path).1
      | succ k => exact ih (List.chain'_cons.mp path).2 k (by simpa using bound)

/-- Cyclic coordinates on a simple list whose last and first vertices
are related. The relation may impose both adjacency and a forbidden-edge test. -/
theorem cyclic_list_coordinates (q : List ι) {a z : ι} {rel : ι → ι → Prop} (nd : q.Nodup)
    (head : q.head?=some a) (tail : q.getLast?=some z) (chain : q.Chain' rel) (close : rel z a)
    [NeZero q.length] :
    ∃v : Fin q.length → ι, Function.Injective v ∧ (∀t,rel (v t) (v (t+1))) ∧ (∀x∈q,∃t,v t=x) := by
  let v (t : Fin q.length) := q.get t
  have nz : q≠[] := fun bad=>by simp [bad] at head
  have front : q[0]'(List.length_pos_iff.mpr nz)=a := by
    cases q with
    | nil => contradiction
    | cons y ys => exact Option.some.inj head
  have back : q[q.length-1]'(by have := List.length_pos_iff.mpr nz; omega)=z := by
    rw [←List.getLast_eq_getElem nz]
    exact Option.some.inj ((List.getLast?_eq_getLast nz).symm.trans tail)
  refine ⟨v,fun _ _ eqv=>nd.get_inj_iff.mp eqv,?_,?_⟩
  · intro t
    have moved : (t+1).val=(t.val+1)%q.length := by
      change (t.val+1%q.length)%q.length=_
      exact Nat.add_mod_mod ..
    by_cases cut : t.val+1<q.length
    · have step : (t+1).val=t.val+1 := moved.trans (Nat.mod_eq_of_lt cut)
      simpa only [v,List.get_eq_getElem,step] using read_next q chain t.val cut
    · have endIdx : t.val=q.length-1 := by have := t.isLt; omega
      have step : (t+1).val=0 := by
        have eqv : t.val+1=q.length := by have := t.isLt; omega
        rw [moved,eqv,Nat.mod_self]
      change rel q[t.val] q[(t+1).val]
      simp only [endIdx,step,front,back]
      exact close
  · intro x hx
    exact List.mem_iff_get.mp hx

end CubicTrap.PentagonFactor.ShieldPort
