import SharpEscape

/-! Endpoint potentials for a bounded change of undirected path edges. -/
namespace PosaExchange

open CubicTrap.SharpRepair

variable {α : Type}

/-- Delete at most k path edges and insert at most k edges; the other edge
occurrences agree as unordered pairs. -/
def AtMost (k : ℕ) (p q : List α) : Prop :=
  ∃ shared cut put : Multiset (Sym2 α), edges p = shared + cut ∧
    edges q = shared + put ∧ cut.card ≤ k ∧ put.card ≤ k

/-- The sum of the potential at the two endpoints (a singleton counts twice). -/
def ends (w : α → ℤ) (p : List α) : ℤ :=
  (p.head?.map w).getD 0 + (p.getLast?.map w).getD 0

def edgeWeight (w : α → ℤ) : Sym2 α → ℤ :=
  Sym2.lift ⟨fun x y => w x + w y, fun _ _ => add_comm ..⟩

@[simp] theorem edgeWeight_pair (w : α → ℤ) (x y : α) :
    edgeWeight w s(x,y) = w x + w y := rfl

private theorem incidence (w : α → ℤ) : ∀ p : List α,
    ((edges p).map (edgeWeight w)).sum + ends w p = 2 * (p.map w).sum
  | [] => by simp [edges, ends]
  | [x] => by simp [edges, ends]; ring
  | x::y::ys => by
    have ih := incidence w (y::ys)
    simp only [edges,List.map_cons,List.sum_cons,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton,edgeWeight_pair] at ⊢
    simp only [ends, List.head?_cons,List.getLast?_cons_cons,Option.map_some,
      Option.getD_some,List.map_cons,List.sum_cons] at ih ⊢
    change _ + (w y + _) = _ at ih
    change _ + (w x + _) = _
    linarith

private theorem weights_on_path (w : α → ℤ) {E : α → α → Prop}
    (hw : ∀ x y, E x y → |w x + w y| ≤ 1) :
    ∀ p : List α, p.Chain' E → ∀ d ∈ edges p, |edgeWeight w d| ≤ 1
  | [], _, d, hd => by simp [edges] at hd
  | [_], _, d, hd => by simp [edges] at hd
  | x::y::ys, hp, d, hd => by
    simp only [edges,Multiset.mem_add,Multiset.mem_singleton] at hd
    rcases hd with rfl | h
    · exact hw x y (List.chain'_cons.mp hp).1
    · exact weights_on_path w hw (y::ys) (List.chain'_cons.mp hp).2 d h

private theorem sum_bound (w : α → ℤ) (l : Multiset (Sym2 α))
    (h : ∀ e ∈ l, |edgeWeight w e| ≤ 1) : |(l.map (edgeWeight w)).sum| ≤ (l.card : ℤ) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hb := ih (fun e he => h e (by simp [he]))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |edgeWeight w a| + |(s.map (edgeWeight w)).sum| := abs_add_le ..
      _ ≤ _ := by omega

/-- A compatible signed endpoint potential changes by at most twice the
number of edges deleted in a single exchange. -/
theorem endpoint_bound {p q : List α} {k : ℕ} (w : α → ℤ) {E : α → α → Prop}
    (hw : ∀ x y, E x y → |w x + w y| ≤ 1)
    (hp : p.Chain' E) (hq : q.Chain' E) (same : p.Perm q) (h : AtMost k p q) :
    |ends w q - ends w p| ≤ 2 * (k : ℤ) := by
  obtain ⟨c,a,b,ha,hb,hak,hbk⟩ := h
  have bounds₁ := sum_bound w a (fun e he => weights_on_path w hw p hp e
    (by rw [ha]; exact Multiset.mem_add.mpr (.inr he)))
  have bounds₂ := sum_bound w b (fun e he => weights_on_path w hw q hq e
    (by rw [hb]; exact Multiset.mem_add.mpr (.inr he)))
  have h₁ := incidence w p
  have h₂ := incidence w q
  rw [ha, Multiset.map_add, Multiset.sum_add] at h₁
  rw [hb, Multiset.map_add, Multiset.sum_add] at h₂
  rw [(same.map w).sum_eq] at h₁
  rw [abs_le] at bounds₁ bounds₂ ⊢
  constructor <;> omega

/-- On an odd path along which signs alternate, the two endpoints have
the same sign. -/
theorem odd_end_sign (c : α → ℤ) : ∀ (p : List α) (a b : α),
    p.Chain' (fun x y => c y = -c x) → p.length % 2 = 1 →
    p.head? = some a → p.getLast? = some b → c a = c b
  | [], _, _, _, h, _, _ => by simp at h
  | [x], _, _, _, _, ha, hb => by simpa using congrArg c ((Option.some.inj ha).symm.trans (Option.some.inj hb))
  | [_x, _y], _, _, _, h, _, _ => by simp at h
  | x::y::z::zs, a, b, hp, ho, ha, hb => by
    have hx : x = a := Option.some.inj ha
    have hxy := (List.chain'_cons.mp hp).1
    have hyz := (List.chain'_cons.mp (List.chain'_cons.mp hp).2).1
    have tail := (List.chain'_cons.mp (List.chain'_cons.mp hp).2).2
    have parity : (z::zs).length % 2 = 1 := by simp only [List.length_cons] at *; omega
    have ih := odd_end_sign c (z::zs) z b tail parity rfl (by simpa using hb)
    subst a
    omega

end PosaExchange
