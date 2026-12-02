import LadderMain

namespace CubicTrap.Alternating.CyclicLadder
open Posa
private abbrev E {m} := @adj m (fun _ => false)
private def A0 (m i : ℕ) := a (m := m) (fun _ => false) (0,false) i
private def B0 (m i : ℕ) := b (m := m) (fun _ => false) (0,false) i
private def reflect {m : ℕ} (x : Vertex m) : Vertex m := (-x.1,x.2)

private theorem reflect_adj {m : ℕ} (x y : Vertex m) (h : E x y = true) :
    E (reflect x) (reflect y) = true := by
  apply (adj_iff ..).mpr
  rcases (adj_iff ..).mp h with rfl|rfl|rfl
  · left; rfl
  · right; right; apply Prod.ext
    · change -(x.1+1) = -x.1-1; ring
    · rfl
  · right; left; apply Prod.ext
    · change -(x.1-1) = -x.1+1; ring
    · rfl

private def arm (m : ℕ) : ℕ → List (Vertex m)
  | 0 => []
  | i+1 => arm m i ++ [A0 m (i+1),B0 m (i+1)]

private theorem arm_len (m i : ℕ) : (arm m i).length = 2*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [arm,ih]; omega

private theorem arm_end (m i : ℕ) :
    (B0 m 0 :: arm m i).getLast? = some (B0 m i) := by
  cases i with
  | zero => rfl
  | succ i => simp [arm,List.getLast?_cons]

private theorem arm_chain (m i : ℕ) (hm : 3 ≤ m) :
    (B0 m 0 :: arm m i).Chain' (fun x y => E x y = true) := by
  let g := frame hm (fun _ => false) ((0,false) : Vertex m)
  induction i with
  | zero => simp [arm]
  | succ i ih =>
    change ((B0 m 0 :: arm m i) ++ [A0 m (i+1), B0 m (i+1)]).Chain' _
    apply List.chain'_append.mpr
    refine ⟨ih, by simpa using symm _ _ _ (g.rim (i+1)),?_⟩
    intro x hx y hy
    rw [arm_end] at hx
    have ex : x = B0 m i := (Option.some.inj hx).symm
    have ey : y = A0 m (i+1) := (Option.some.inj hy).symm
    exact ex ▸ ey ▸ g.ahead i

private theorem mem_arm {m k} (x : Vertex m) :
    x ∈ arm m k ↔ ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ x.1 = (j : ZMod m) := by
  have col (j : ℕ) : x = A0 m j ∨ x = B0 m j ↔ x.1 = (j : ZMod m) := by
    have ha : (A0 m j).1 = (j : ZMod m) := by simp [A0,height_a]
    have hb : (B0 m j).1 = (j : ZMod m) := by simp [B0,height_b]
    constructor
    · rintro (h|h)
      · exact h ▸ ha
      · exact h ▸ hb
    · intro h
      by_cases hr : x.2 = (A0 m j).2
      · exact .inl (Prod.ext (h.trans ha.symm) hr)
      · refine .inr (Prod.ext (h.trans hb.symm) ?_)
        change x.2 = !(A0 m j).2
        cases hx : x.2 <;> cases hy : (A0 m j).2 <;> simp_all
  induction k with
  | zero => simp [arm]
  | succ k ih =>
    simp only [arm,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,ih,col]
    constructor
    · rintro (⟨j,hj,hk,he⟩|he)
      · exact ⟨j,hj,by omega,he⟩
      · exact ⟨_,by omega,le_rfl,he⟩
    · rintro ⟨j,hj,hk,he⟩
      by_cases eq : j=k+1
      · exact .inr (eq ▸ he)
      · exact .inl ⟨j,hj,by omega,he⟩

/-- Independent positive and negative arms meet at the surviving vertex of column zero. -/
private def splitSnake (m left right : ℕ) : List (Vertex m) :=
  (arm m left).reverse ++ B0 m 0 :: (arm m right).map reflect

def snake (r : ℕ) : List (Vertex (2*r+1)) := splitSnake (2*r+1) r r

def evenSnake (r : ℕ) : List (Vertex (2*r+2)) := splitSnake (2*r+2) r (r+1)

private theorem reflect_fixed (m : ℕ) : reflect (B0 m 0) = B0 m 0 := by
  apply Prod.ext
  · change -(0 : ZMod m) = 0; simp
  · rfl

private theorem split_chain (m l r : ℕ) (hm : 3 ≤ m) :
    (splitSnake m l r).Chain' (fun x y => E x y = true) := by
  have h := arm_chain m l hm
  have hl := List.chain'_reverse.mpr (h.imp (fun _ _ he => symm _ _ _ he))
  have hr' : ((B0 m 0 :: arm m r).map reflect).Chain' (fun x y => E x y = true) :=
    List.chain'_map_of_chain' (@reflect m) (fun _ _ he => reflect_adj _ _ he) (arm_chain m r hm)
  rw [List.map_cons,reflect_fixed] at hr'
  apply List.chain'_append.mpr
  rw [List.reverse_cons] at hl
  obtain ⟨left,_,join⟩ := List.chain'_append.mp hl
  exact ⟨left,hr',fun u hu v hv => join u hu v hv⟩

private theorem split_support (m l r : ℕ) (hm : m=l+r+1) (x : Vertex m) :
    x ∈ splitSnake m l r ↔ x ≠ (0,false) := by
  haveI : NeZero m := ⟨by omega⟩
  have center : B0 m 0 = (0,true) := rfl
  have pos {j : ℕ} (hj : 0<j) (hj' : j<m) : (j : ZMod m) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hj ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    omega
  simp only [splitSnake,List.mem_append,List.mem_reverse,List.mem_cons,List.mem_map,mem_arm,center]
  constructor
  · rintro (⟨j,hj,hj',he⟩|he|⟨y,hy,he⟩) hx
    · subst x; exact pos hj (by omega) he.symm
    · rw [hx] at he; exact Bool.noConfusion (congrArg Prod.snd he)
    · obtain ⟨j,hj,hj',hy'⟩ := hy
      have h := congrArg Prod.fst (he.trans hx)
      change -y.1 = 0 at h
      exact pos hj (by omega) (hy'.symm.trans (neg_eq_zero.mp h))
  · intro hx
    let j := x.1.val
    have hj : j < m := ZMod.val_lt _
    have hjc : (j : ZMod m) = x.1 := ZMod.natCast_zmod_val _
    by_cases zero : j=0
    · right; left
      have he : x.1=0 := by rw [←hjc,zero]; simp
      refine Prod.ext he ?_
      cases hh : x.2
      · exact False.elim (hx (Prod.ext he hh))
      · rfl
    by_cases low : j≤l
    · exact .inl ⟨j,by omega,low,hjc.symm⟩
    · right; right
      let k := m-j
      have hk : (k : ZMod m) = -x.1 := by
        dsimp [k]; rw [Nat.cast_sub (by omega),hjc,ZMod.natCast_self,zero_sub]
      refine ⟨reflect x,⟨k,by dsimp [k]; omega,by dsimp [k]; omega,hk.symm⟩,?_⟩
      exact Prod.ext (neg_neg _) rfl

private theorem split_witness (m l r : ℕ) (hm : m=l+r+1) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (splitSnake m l r).Nodup ∧ (splitSnake m l r).Chain' (fun x y => E x y = true) ∧
    (∀ x, x ∈ splitSnake m l r ↔ x ≠ (0,false)) ∧
    ∀ x, IsEnd (splitSnake m l r) x → x.1 = (l : ZMod m) ∨ x.1 = -(r : ZMod m) := by
  haveI : NeZero m := ⟨by omega⟩
  have len : (splitSnake m l r).length = 2*m-1 := by simp [splitSnake,arm_len]; omega
  have fin : (splitSnake m l r).toFinset = Finset.univ.erase (0,false) := by
    ext x; simp [split_support m l r hm]
  have card : (splitSnake m l r).toFinset.card = (splitSnake m l r).length := by
    rw [fin,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,len]
    simp [Vertex,Fintype.card_prod,ZMod.card,Nat.mul_comm]
  have nd : (splitSnake m l r).Nodup := by
    apply List.dedup_eq_self.mp
    exact (List.dedup_sublist _).eq_of_length (by simpa only [List.card_toFinset] using card)
  refine ⟨nd,split_chain m l r (by omega),split_support m l r hm,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases hx with h|h
  · have eq : B0 m (i+1)=x := by simpa [splitSnake,arm,List.getLast?_append,List.getLast?_cons] using h
    exact .inl (eq ▸ (show (B0 m (i+1)).1 = ((i+1 : ℕ) : ZMod m) by simp [B0,height_b]))
  · have eq : reflect (B0 m (j+1))=x := by simpa [splitSnake,arm,List.getLast?_append,List.getLast?_cons] using h
    exact .inr (eq ▸ congrArg Neg.neg (show (B0 m (j+1)).1 = ((j+1 : ℕ) : ZMod m) by simp [B0,height_b]))

theorem snake_witness (r : ℕ) (hr : 1 ≤ r) :
    (snake r).Nodup ∧ (snake r).Chain' (fun x y => E x y = true) ∧
    (∀ x, x ∈ snake r ↔ x ≠ (0,false)) ∧
    ∀ x, IsEnd (snake r) x → x.1 = (r : ZMod (2*r+1)) ∨ x.1 = -(r : ZMod (2*r+1)) :=
  split_witness _ r r (by omega) hr hr

theorem even_snake_witness (r : ℕ) (hr : 1 ≤ r) :
    (evenSnake r).Nodup ∧ (evenSnake r).Chain' (fun x y => E x y = true) ∧
    (∀ x, x ∈ evenSnake r ↔ x ≠ (0,false)) ∧
    ∀ x, IsEnd (evenSnake r) x → x.1 = (r : ZMod (2*r+2)) ∨ x.1 = -((r+1 : ℕ) : ZMod (2*r+2)) :=
  split_witness _ r (r+1) (by omega) hr (by omega)

theorem even_snake_length (r : ℕ) : (evenSnake r).length = 4*r+3 := by
  simp [evenSnake,splitSnake,arm_len]; omega

theorem even_snake_ends (r : ℕ) (hr : 1 ≤ r) :
    ∃ x y, (evenSnake r).head? = some x ∧ (evenSnake r).getLast? = some y ∧
      x.1 = (r : ZMod (2*r+2)) ∧ y.1 = -((r+1 : ℕ) : ZMod (2*r+2)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  refine ⟨B0 _ (i+1),reflect (B0 _ ((i+1)+1)),?_,?_,?_,?_⟩
  · simp [evenSnake,splitSnake,arm,List.getLast?_append,List.getLast?_cons]
  · simp [evenSnake,splitSnake,arm,List.getLast?_append,List.getLast?_cons]
  · simp [B0,height_b]
  · change -(B0 _ ((i+1)+1)).1 = _
    simp [B0,height_b]

end CubicTrap.Alternating.CyclicLadder
#print axioms CubicTrap.Alternating.CyclicLadder.snake_witness

#print axioms CubicTrap.Alternating.CyclicLadder.even_snake_witness
