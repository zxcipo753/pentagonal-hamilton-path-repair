import DoubleShortcut
import Mathlib.Data.List.Chain

/-! Incidences of an undirected edge in a simple path ordering. -/
namespace CubicTrap.Alternating
open SharpRepair PosaExchange
variable {α : Type} {p : List α} {x y z a b : α}

def Uses (p : List α) (x y : α) : Prop := s(x,y) ∈ edges p

theorem uses_symm (h : Uses p x y) : Uses p y x := by
  simpa only [Uses,Sym2.eq_swap] using h

private theorem peel_uses (a b : α) (l : List α) (x y : α) :
    Uses (a::b::l) x y ↔ (x=a ∧ y=b ∨ x=b ∧ y=a) ∨ Uses (b::l) x y := by
  simp only [Uses,edges,Multiset.mem_add,Multiset.mem_singleton,Sym2.eq_iff]

theorem uses_mem (h : Uses p x y) : x ∈ p := by
  induction p with
  | nil => simp [Uses,edges] at h
  | cons a p ih =>
    cases p with
    | nil => simp [Uses,edges] at h
    | cons b l =>
      rcases (peel_uses ..).mp h with (⟨rfl,_⟩|⟨rfl,_⟩)|hs
      · simp
      · simp
      · exact List.mem_cons_of_mem _ (ih hs)

theorem uses_mem_right (h : Uses p x y) : y ∈ p := uses_mem (uses_symm h)

private theorem first_uses {v u : α} {l : List α} (hn : v ∉ l) :
    Uses (v::l) v u ↔ l.head? = some u := by
  cases l with
  | nil => simp [Uses,edges]
  | cons b l =>
    constructor
    · intro h
      rcases (peel_uses ..).mp h with (⟨_,hu⟩|⟨hv,_⟩)|ht
      · simp [hu]
      · exact (hn (by simp [hv])).elim
      · exact (hn (uses_mem ht)).elim
    · intro h
      apply (peel_uses ..).mpr
      exact Or.inl (Or.inl ⟨rfl,(Option.some.inj h).symm⟩)

private theorem split_edges (l : List α) (x : α) (r : List α) :
    edges (l ++ x::r) = edges (l ++ [x]) + edges (x::r) := by
  induction l with
  | nil => simp [edges]
  | cons a s ih =>
    cases s with
    | nil => simp [edges]
    | cons b s =>
      simpa only [List.cons_append,edges,add_assoc] using congrArg ({s(a,b)} + ·) ih

private theorem split_uses (l r : List α) (x y : α) (hn : (l ++ x::r).Nodup) :
    Uses (l ++ x::r) x y ↔ l.getLast? = some y ∨ r.head? = some y := by
  have hdis := List.nodup_append.mp hn
  have hx : x ∉ l := fun h => hdis.2.2 h (by simp)
  have hrev : x ∉ l.reverse := by simpa using hx
  have hright := (List.nodup_cons.mp hdis.2.1).1
  change s(x,y) ∈ edges (l ++ x::r) ↔ _
  rw [split_edges,Multiset.mem_add]
  rw [← reverse_edges (l ++ [x])]
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
  change Uses (x :: l.reverse) x y ∨ Uses (x::r) x y ↔ _
  rw [first_uses hrev,first_uses hright,List.head?_reverse]

theorem neighbors_of_two (hn : p.Nodup) (hab : a ≠ b) (ha : Uses p x a)
    (hb : Uses p x b) (hz : Uses p x z) : z=a ∨ z=b := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (uses_mem ha)
  rw [split_uses l r x a hn] at ha
  rw [split_uses l r x b hn] at hb
  rw [split_uses l r x z hn] at hz
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hz with hz|hz <;> simp_all

theorem not_end_of_two (hn : p.Nodup) (hab : a ≠ b) (ha : Uses p x a) (hb : Uses p x b) :
    p.head? ≠ some x ∧ p.getLast? ≠ some x := by
  have one {s : List α} (h : s.Nodup) (h₁ : Uses s x a) (h₂ : Uses s x b) :
      s.head? ≠ some x := by
    intro hh
    obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hh
    rw [first_uses (List.nodup_cons.mp h).1] at h₁ h₂
    exact hab (Option.some.inj (h₁.symm.trans h₂))
  refine ⟨one hn ha hb,?_⟩
  rw [← List.head?_reverse]
  exact one (List.nodup_reverse.mpr hn)
    (by simpa only [Uses,reverse_edges] using ha) (by simpa only [Uses,reverse_edges] using hb)

theorem interior_two (hn : p.Nodup) (hx : x ∈ p) (hh : p.head? ≠ some x)
    (ht : p.getLast? ≠ some x) : ∃ a b, a ≠ b ∧ Uses p x a ∧ Uses p x b := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  rcases List.eq_nil_or_concat l with rfl|⟨l,a,rfl⟩
  · exact (hh rfl).elim
  cases r with
  | nil => simp at ht
  | cons b r =>
    have hdis := (List.nodup_append.mp hn).2.2
    have ha : a ∈ l.concat a := by simp [List.concat_eq_append]
    have hab : a ≠ b := fun eq => hdis ha (by simp [eq])
    refine ⟨a,b,hab,(split_uses _ _ _ _ hn).mpr (.inl ?_),(split_uses _ _ _ _ hn).mpr (.inr rfl)⟩
    simp [List.concat_eq_append]

theorem uses_legal {e : α → α → Bool} (sym : ∀ a b, e a b = true → e b a = true)
    (hp : p.Chain' (fun a b => e a b = true)) (h : Uses p x y) : e x y = true := by
  induction p with
  | nil => simp [Uses,edges] at h
  | cons a p ih =>
    cases p with
    | nil => simp [Uses,edges] at h
    | cons b l =>
      rcases (peel_uses ..).mp h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
      · exact (List.chain'_cons'.mp hp).1 _ rfl
      · exact sym _ _ ((List.chain'_cons'.mp hp).1 _ rfl)
      · exact ih hp.tail h
end CubicTrap.Alternating
