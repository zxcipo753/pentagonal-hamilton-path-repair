import SplitWreath

namespace CubicTrap.Alternating.SplitWreath
open private across mate next adj_iff from SplitWreath

private def base (m : ℕ) : List (Vertex m) :=
  [(1,true,false),(1,false,false),(0,true,false),(0,false,true),
   (0,true,true),(1,false,true),(1,true,true)]

private def block (m i : ℕ) : List (Vertex m) :=
  [(i,false,true),(i,true,false),(i,false,false),(i,true,true)]

private def word (m : ℕ) : ℕ → List (Vertex m)
  | 0 => base m
  | k+1 => word m k ++ block m (k+2)

private theorem length_word (m k : ℕ) : (word m k).length = 4*k+7 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [word,block,ih]; omega

private theorem last_word (m k : ℕ) :
    (word m k).getLast? = some (((k+1 : ℕ) : ZMod m),true,true) := by
  cases k <;> simp [word,base,block,List.getLast?_append]
  ring

private theorem first_word (m k : ℕ) :
    (word m k).head? = some (1,true,false) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [word,List.head?_append,ih]

private theorem legal_word (m k : ℕ) : (word m k).Chain' (fun u v => adj u v = true) := by
  induction k with
  | zero => simp [word,base,adj,across,mate,next,List.chain'_cons']
  | succ k ih =>
    apply List.chain'_append.mpr
    refine ⟨ih,?_,?_⟩
    · simp [block,adj,across,mate,next,List.chain'_cons']
    · intro x hx y hy
      rw [last_word] at hx
      have hx' := (Option.some.inj hx).symm
      have hy' := (Option.some.inj hy).symm
      rw [hx',hy']
      unfold adj
      apply decide_eq_true
      right; right
      apply Prod.ext
      · change ((k+2 : ℕ) : ZMod m) = ((k+1 : ℕ) : ZMod m)+1
        push_cast; ring
      · rfl

private theorem covers (m k : ℕ) (j : ℕ) (hj : j ≤ k+1) (s b : Bool)
    (h : j ≠ 0 ∨ s=true ∨ b=true) : ((j : ZMod m),s,b) ∈ word m k := by
  induction k with
  | zero =>
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> cases s <;> cases b <;> simp_all [word,base]
  | succ k ih =>
    change _ ∈ word m k ++ block m (k+2)
    by_cases le : j ≤ k+1
    · exact List.mem_append_left _ (ih le)
    · have eq : j=k+2 := by omega
      apply List.mem_append_right
      subst j; cases s <;> cases b <;> simp [block]

/-- At every order a specific path has both ends outside the neighbourhood of its omitted vertex. -/
theorem sharp (m : ℕ) (hm : 3 ≤ m) : ∃ p : List (Vertex m),
    p.Nodup ∧ p.Chain' (fun u v => adj u v = true) ∧ (∀ x, x ∈ p ↔ x ≠ (0,false,false)) ∧
    (∀ x, IsEnd p x → adj (0,false,false) x ≠ true) := by
  haveI : NeZero m := ⟨by omega⟩
  let k := m-2
  let p := word m k
  have sub : (Finset.univ.erase ((0,false,false) : Vertex m)) ⊆ p.toFinset := by
    rintro ⟨c,s,b⟩ hx
    have h := (Finset.mem_erase.mp hx).1
    apply List.mem_toFinset.mpr
    have j := ZMod.val_lt c
    have hc := ZMod.natCast_zmod_val c
    have ne : c.val ≠ 0 ∨ s=true ∨ b=true := by
      by_contra! h'
      obtain ⟨hz,hs,hb⟩ := h'
      rw [hz,Nat.cast_zero] at hc
      cases s <;> cases b <;> simp_all
    simpa using covers m k c.val (by dsimp [k];omega) s b ne
  have len : p.length = 4*m-1 := by rw [show p = word m k from rfl,length_word];dsimp [k];omega
  have ec : (Finset.univ.erase ((0,false,false) : Vertex m)).card = 4*m-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    simp [Vertex,Fintype.card_prod,ZMod.card,Nat.mul_comm]
  have ce : p.toFinset.card = p.length := by
    have h₁ := Finset.card_le_card sub
    have h₂ := List.toFinset_card_le p
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have nd : p.Nodup := List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length
    (by simpa only [List.card_toFinset] using ce))
  refine ⟨p,nd,legal_word ..,?_,?_⟩
  · intro x; change x ∈ word m k ↔ _
    rw [← List.mem_toFinset,← show Finset.univ.erase ((0,false,false) : Vertex m) = (word m k).toFinset from eq]
    simp
  · intro x hx
    rcases hx with hx|hx
    · rw [first_word] at hx
      have he := (Option.some.inj hx).symm
      rw [he]
      have nz (i : ℕ) (lo : 0 < i) (hi : i < m) : (i : ZMod m) ≠ 0 := by
        intro h;have := Nat.le_of_dvd lo ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h);omega
      have eno : (1 : ZMod m) ≠ 0 := by exact_mod_cast nz 1 (by decide) (by omega)
      have two : (2 : ZMod m) ≠ 0 := by exact_mod_cast nz 2 (by decide) (by omega)
      have diff : (1 : ZMod m) ≠ -1 := fun e => two (by linear_combination e)
      simp [adj,across,mate,next,eno,diff]
    · rw [last_word] at hx
      have he := (Option.some.inj hx).symm
      rw [he]
      have nz : ((k+1 : ℕ) : ZMod m) ≠ 0 := by
        intro h
        have := Nat.le_of_dvd (by omega : 0<k+1) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
        dsimp [k] at *;omega
      push_cast at nz
      simp [adj,across,mate,next,nz]

end CubicTrap.Alternating.SplitWreath
#print axioms CubicTrap.Alternating.SplitWreath.sharp
