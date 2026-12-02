import MatchingDifference

namespace CubicTrap.PentagonFactor
open SharpRepair PosaExchange
open private PosaExchange.incidence from PositionalBound
variable {α : Type}

private theorem sum_floor {β : Type} (w : β → ℤ) (f : β → Prop) [DecidablePred f]
    (s : Multiset β) (low : ∀ e ∈ s, -2 ≤ w e)
    (markedVal : ∀ e ∈ s, f e → w e = 2) :
    4 * ((s.filter f).card : ℤ) - 2 * s.card ≤ (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    have ih' := ih (fun d hd => low d (by simp [hd])) (fun d hd => markedVal d (by simp [hd]))
    have he := low e (by simp)
    by_cases he' : f e
    · have eq := markedVal e (by simp) he'
      simp only [Multiset.filter_cons_of_pos _ he', Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      omega
    · simp only [Multiset.filter_cons_of_neg _ he', Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      omega

private theorem ends_bounds (w : α → ℤ) (wb : ∀ x, -1 ≤ w x ∧ w x ≤ 1) (P : List α) :
    -2 ≤ ends w P ∧ ends w P ≤ 2 := by
  have bound (u : Option α) : -1 ≤ (u.map w).getD 0 ∧ (u.map w).getD 0 ≤ 1 := by
    cases u with
    | none => simp
    | some x => exact wb x
  have a := bound P.head?
  have b := bound P.getLast?
  unfold ends
  omega

/-- A change of at most k edges in each direction between orders of the same
vertices can change the status of at most k+1 undirected matching edges. -/
theorem matchingDifference_le {P T : List α} {k : ℕ} (m : α → α)
    (im : Function.Involutive m) (same : P.Perm T) (edit : AtMost k P T) :
    matchingDifference m P T ≤ k+1 := by
  classical
  let A := edges P - edges T
  let B := edges T - edges P
  let C := edges P ∩ edges T
  have hA : edges P = C + A := by
    ext e
    simp [A,C,Multiset.count_sub,Multiset.count_inter]
    omega
  have hB : edges T = C + B := by
    ext e
    simp [B,C,Multiset.count_sub,Multiset.count_inter]
    omega
  obtain ⟨shared,cut,put,cut_eq,put_eq,cut_bound,put_bound⟩ := edit
  have card_res (s t : Multiset (Sym2 α)) : (s-t).card ≤ s.card :=
    Multiset.card_le_card (tsub_le_self)
  have ak : A.card ≤ k := by
    simpa only [A,cut_eq,put_eq,add_tsub_add_eq_tsub_left] using (card_res cut put).trans cut_bound
  have bk : B.card ≤ k := by
    simpa only [B,cut_eq,put_eq,add_tsub_add_eq_tsub_left] using (card_res put cut).trans put_bound
  have disjoint (e : Sym2 α) (ha : e ∈ A) (hb : e ∈ B) : False := by
    have h₁ := Multiset.count_pos.mpr ha
    have h₂ := Multiset.count_pos.mpr hb
    simp only [A,B,Multiset.count_sub] at h₁ h₂
    omega
  let w (x : α) : ℤ := if s(x,m x) ∈ A then 1 else if s(x,m x) ∈ B then -1 else 0
  have wb (x : α) : -1 ≤ w x ∧ w x ≤ 1 := by
    by_cases ha : s(x,m x) ∈ A <;> by_cases hb : s(x,m x) ∈ B <;> norm_num [w,ha,hb]
  have wm (x : α) : w (m x) = w x := by simp only [w,im x,show s(m x,x)=s(x,m x) from Sym2.eq_swap]
  have eb (e : Sym2 α) : -2 ≤ edgeWeight w e ∧ edgeWeight w e ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ x y => have h₁ := wb x; have h₂ := wb y; simp only [edgeWeight_pair]; omega
  have valA (e : Sym2 α) (mem : e ∈ A) (matched : marked m e) : edgeWeight w e = 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have me := (marked_pair m im x y).mp matched
      subst y
      rw [edgeWeight_pair,wm]
      simp [w,mem]
  have valB (e : Sym2 α) (mem : e ∈ B) (matched : marked m e) : -(edgeWeight w e) = 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have me := (marked_pair m im x y).mp matched
      subst y
      rw [edgeWeight_pair,wm]
      have noA : s(x,m x) ∉ A := fun h => disjoint _ h mem
      norm_num [w,noA,mem]
  have floorA := sum_floor (edgeWeight w) (marked m) A (fun e _ => (eb e).1) valA
  have floorB := sum_floor (fun e => -(edgeWeight w e)) (marked m) B
    (fun e _ => by change -2 ≤ -edgeWeight w e; have hb := (eb e).2; omega) valB
  have neg_sum (l : Multiset (Sym2 α)) :
      (l.map (fun e => -(edgeWeight w e))).sum = -(l.map (edgeWeight w)).sum := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons e s ih => simp [ih, add_comm]
  rw [neg_sum] at floorB
  have p := PosaExchange.incidence w P
  have t := PosaExchange.incidence w T
  rw [hA,Multiset.map_add,Multiset.sum_add,(same.map w).sum_eq] at p
  rw [hB,Multiset.map_add,Multiset.sum_add] at t
  have wp := ends_bounds w wb P
  have wt := ends_bounds w wb T
  change (matchingEdges m P - matchingEdges m T).card + _ ≤ _
  simp only [matchingEdges,←Multiset.filter_sub]
  change (A.filter (marked m)).card + (B.filter (marked m)).card ≤ k+1
  omega

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.matchingDifference_le
