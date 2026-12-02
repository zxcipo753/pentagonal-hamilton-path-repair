import FrontGain

namespace CubicTrap.RootMoves
open Posa PosaExchange SharpRepair Alternating
open private CubicTrap.Alternating.join_edges from ExchangeAfter

variable {α : Type} {e : α → α → Bool}

/-- A right rotation from end z, at pivot x, exposing y. -/
def Pivot (e : α → α → Bool) (p : List α) (z x y : α) (q : List α) : Prop :=
  p.getLast? = some z ∧ e z x = true ∧ ∃ l t,
    p = l ++ x :: y :: t ∧ q = l ++ x :: (y :: t).reverse

private theorem split_unique {x : α} {l r a b : List α}
    (nd : (l ++ x :: r).Nodup) (h : l ++ x :: r = a ++ x :: b) : l = a ∧ r = b := by
  induction l generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons v a =>
      have hd := (List.cons.inj h).2
      exact ((List.nodup_cons.mp nd).1 (hd ▸ List.mem_append_right a (.head _))).elim
  | cons v l ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      exact ((List.nodup_cons.mp nd).1 (List.mem_append_right l (.head _))).elim
    | cons w a =>
      obtain ⟨rfl,hr⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih (List.nodup_cons.mp nd).2 hr
      exact ⟨rfl,rfl⟩

theorem Pivot.move {p q z x y} (h : Pivot e p z x y q) : q ∈ rightMoves e p := by
  obtain ⟨hz,adj,l,t,eq₁,eq₂⟩ := h
  rw [rightMoves,hz]
  exact turnsFrom_iff.mpr ⟨l,x,y::t,eq₁,adj,eq₂⟩

theorem Pivot.last {p q z x y} (h : Pivot e p z x y q) : q.getLast? = some y := by
  obtain ⟨_,_,l,t,_,rfl⟩ := h
  rw [List.reverse_cons]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    List.getLast?_append_of_ne_nil (l ++ x :: t.reverse) (show [y] ≠ [] by simp)

theorem Pivot.balance {p q z x y} (h : Pivot e p z x y q) :
    edges p + {s(x,z)} = edges q + {s(x,y)} := by
  obtain ⟨hz,_,l,t,rfl,rfl⟩ := h
  have hend : (y::t).getLast? = some z := by simpa using hz
  have h₁ := CubicTrap.Alternating.join_edges (show (l++[x]).getLast? = some x by simp)
      (show (y::t).head? = some y from rfl)
  have h₂ := CubicTrap.Alternating.join_edges (show (l++[x]).getLast? = some x by simp)
      (show (y::t).reverse.head? = some z by rw [List.head?_reverse]; exact hend)
  simp only [List.append_assoc,List.singleton_append,reverse_edges] at h₁ h₂
  rw [h₁,h₂]; abel

theorem pivot_at {p : List α} {z x} (last : p.getLast?=some z)
    (mem : x ∈ p) (ne : x ≠ z) (adj : e z x=true) : ∃ y q, Pivot e p z x y q := by
  obtain ⟨l,t,rfl⟩ := List.append_of_mem mem
  cases t with
  | nil => simp at last; exact (ne last).elim
  | cons y t => exact ⟨y,_,last,adj,l,t,rfl,rfl⟩

theorem move_data {p q : List α} {z} (last : p.getLast?=some z)
    (loopless : e z z=false) (move : q ∈ rightMoves e p) : ∃ x y, Pivot e p z x y q := by
  rw [rightMoves,last] at move
  obtain ⟨l,x,t,eq₁,adj,eq₂⟩ := turnsFrom_iff.mp move
  cases t with
  | nil => rw [eq₁] at last; simp at last; subst x; simp [loopless] at adj
  | cons y t => exact ⟨x,y,last,adj,l,t,eq₁,eq₂⟩

theorem pivot_unique {p q r z x y w} (nd : p.Nodup)
    (h : Pivot e p z x y q) (h' : Pivot e p z x w r) : y=w ∧ q=r := by
  obtain ⟨_,_,l,t,hp,rfl⟩ := h
  obtain ⟨_,_,a,b,hp',rfl⟩ := h'
  obtain ⟨rfl,he⟩ := split_unique (hp ▸ nd) (hp.symm.trans hp')
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  exact ⟨rfl,rfl⟩

theorem pivot_from_output {p q z x a y w} (nd : p.Nodup)
    (h : Pivot e p z x y q) (h' : Pivot e p z a w q) : x=a := by
  have same : y=w := Option.some.inj (h.last.symm.trans h'.last)
  subst w
  obtain ⟨_,_,l,t,hp,_⟩ := h
  obtain ⟨_,_,l',t',hp',_⟩ := h'
  have q₁ : p = (l++[x]) ++ y::t := by simpa using hp
  have q₂ : p = (l'++[a]) ++ y::t' := by simpa using hp'
  have left := (split_unique (q₁ ▸ nd) (q₁.symm.trans q₂)).1
  simpa using congrArg List.getLast? left

theorem Pivot.inverse {p q z x y} (sym : ∀ a b, e a b=true → e b a=true)
    (lp : p.Chain' (fun a b => e a b=true)) (h : Pivot e p z x y q) :
    Pivot e q y x z p := by
  have qlast := h.last
  obtain ⟨hz,_,l,t,pEq,qEq⟩ := h
  have xy := (List.chain'_cons.mp (List.chain'_append.mp (pEq ▸ lp)).2.1).1
  have last : (y::t).getLast? = some z := by rw [pEq] at hz; simpa using hz
  have head : (y::t).reverse.head? = some z := by rw [List.head?_reverse]; exact last
  obtain ⟨t',right⟩ := List.head?_eq_some_iff.mp head
  refine ⟨qlast,sym x y xy,l,t',by rw [qEq,right],?_⟩
  have rev := congrArg List.reverse right
  simpa only [List.reverse_reverse] using pEq.trans (congrArg (fun s => l ++ x::s)
    (by simpa only [List.reverse_reverse] using rev))

theorem right_move_inverse {p q z} (sym : ∀ a b, e a b=true → e b a=true)
    (lp : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z) (loopless : e z z=false)
    (move : q ∈ rightMoves e p) : p ∈ rightMoves e q := by
  obtain ⟨_,_,h⟩ := move_data last loopless move
  exact (h.inverse sym lp).move

theorem proper_right_two [DecidableEq α] {p : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true))
    (sym : ∀ a b, e a b=true → e b a=true) (loopless : e z z=false)
    (last : p.getLast?=some z) (size : 2 ≤ p.length)
    (neighbors : Finset α) (degree : neighbors.card=3)
    (adj : ∀ x, x∈neighbors ↔ e z x=true) (inside : ∀ x ∈ neighbors, x ∈ p) :
    ∃ q r, q ≠ r ∧ q ≠ p ∧ r ≠ p ∧ q ∈ rightMoves e p ∧ r ∈ rightMoves e p ∧
      ∀ t ∈ rightMoves e p, t=p ∨ t=q ∨ t=r := by
  obtain ⟨a,pa⟩ := List.getLast?_eq_some_iff.mp last
  rcases List.eq_nil_or_concat a with rfl|⟨l,w,asnoc⟩
  · simp [pa] at size
  have hp : p = l ++ w::[z] := by simp [pa,asnoc,List.concat_eq_append]
  have leg : (l ++ [w,z]).Chain' (fun a b => e a b=true) := hp ▸ legal
  have wz := (List.chain'_cons.mp (List.chain'_append.mp leg).2.1).1
  have wn := (adj w).mpr (sym w z wz)
  have wh : Pivot e p z w z p := ⟨last,sym w z wz,l,[],hp,by simpa using hp⟩
  have card : (neighbors.erase w).card=2 := by rw [Finset.card_erase_of_mem wn,degree]
  obtain ⟨u,v,uv,set⟩ := Finset.card_eq_two.mp card
  have hu : u ∈ neighbors.erase w := by rw [set]; simp
  have hv : v ∈ neighbors.erase w := by rw [set]; simp
  obtain ⟨uw,un⟩ := Finset.mem_erase.mp hu
  obtain ⟨vw,vn⟩ := Finset.mem_erase.mp hv
  have choose {x} (h : x∈neighbors) : ∃ y t, Pivot e p z x y t :=
    pivot_at last (inside x h) (by intro eq; have he := (adj x).mp h; rw [eq,loopless] at he; contradiction) ((adj x).mp h)
  obtain ⟨y,q,hq⟩ := choose un
  obtain ⟨y',r,hr⟩ := choose vn
  refine ⟨q,r,?_,?_,?_,hq.move,hr.move,?_⟩
  · rintro rfl; exact uv (pivot_from_output nd hq hr)
  · rintro rfl; exact uw (pivot_from_output nd hq wh)
  · rintro rfl; exact vw (pivot_from_output nd hr wh)
  · intro t mt
    obtain ⟨x,y,ht⟩ := move_data last loopless mt
    by_cases same : x=w
    · subst x; exact .inl (pivot_unique nd ht wh).2
    have hx := Finset.mem_erase.mpr ⟨same,(adj x).mpr ht.2.1⟩
    rw [set] at hx
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · exact .inr (.inl (pivot_unique nd ht hq).2)
    obtain rfl := Finset.mem_singleton.mp hx'
    exact .inr (.inr (pivot_unique nd ht hr).2)

#print axioms proper_right_two
#print axioms right_move_inverse

end CubicTrap.RootMoves
