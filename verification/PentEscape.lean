import FrontGain
import FrontPivot
import Mathlib.Tactic.FinCases

namespace CubicTrap.PentEscape
open Posa PosaExchange SharpRepair Alternating
open private CubicTrap.Alternating.join_edges from ExchangeAfter
open private CubicTrap.Alternating.pair_mem from LadderLocal

variable {α : Type} {e : α → α → Bool} {m : α → α}

/-- The distinguished pentagon, with its two rim neighbours and its matching neighbour. -/
structure Rim (e : α → α → Bool) (m : α → α) where
  f : Fin 5 ↪ α
  adj : ∀ i x, e (f i) x = true ↔ x = f (i-1) ∨ x = f (i+1) ∨ x = m (f i)
  external : ∀ i j, m (f i) ≠ f j

/-- Each step rotates the right end, and every visited state meets the given floor. -/
inductive RightRun (e : α → α → Bool) (m : α → α) (k : ℕ) :
    ℕ → List α → List α → Prop where
  | start {p} : k ≤ matchCount m p → RightRun e m k 0 p p
  | step {n p q r} : RightRun e m k n p q → r ∈ rightMoves e q →
      k ≤ matchCount m r → RightRun e m k (n+1) p r

theorem RightRun.rotations {k n p q} (h : RightRun e m k n p q) : Rotations e n p q := by
  induction h with
  | start => exact .start
  | step _ mv _ ih => exact ih.right mv

theorem RightRun.head {k n p q} (h : RightRun e m k n p q) : q.head? = p.head? := by
  induction h with
  | start => rfl
  | @step _ _ q r _ move _ ih =>
    match hh : q.getLast? with
    | none => simp [rightMoves,hh] at move
    | some z =>
      rw [rightMoves,hh] at move
      obtain ⟨l,x,t,qp,_,rfl⟩ := turnsFrom_iff.mp move
      rw [←ih,qp]
      cases l <;> rfl

private def Next (p : List α) (a b : α) := ∃ l t, p = l ++ a::b::t

private theorem next_cons (x a b : α) (p : List α) :
    Next (x::p) a b ↔ (x=a ∧ p.head?=some b) ∨ Next p a b := by
  constructor
  · rintro ⟨l,t,eq⟩
    cases l with
    | nil => cases eq; exact .inl ⟨rfl,rfl⟩
    | cons y l =>
      exact .inr ⟨l,t,(List.cons.inj eq).2⟩
  · rintro (⟨rfl,h⟩|⟨l,t,eq⟩)
    · obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp h
      exact ⟨[],s,rfl⟩
    · exact ⟨x::l,t,congrArg (x::·) eq⟩

private def Precedes (p : List α) (a u b v : α) : Prop :=
  ∃ l s t, p = l ++ a::u::(s ++ b::v::t)

private theorem sequence_pairs {a u b v : α} (ab : a ≠ b) (ub : u ≠ b)
    (va : v ≠ a) (p : List α) (pa : Next p a u) (pb : Next p b v) :
    Precedes p a u b v ∨ Precedes p b v a u := by
  induction p with
  | nil => obtain ⟨l,t,h⟩ := pa; simp at h
  | cons x p ih =>
    rcases (next_cons ..).mp pa with ⟨rfl,hu⟩|ta
    · rcases (next_cons ..).mp pb with ⟨he,_⟩|tb
      · exact (ab he).elim
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hu
        obtain ⟨l,t,eq⟩ := ((next_cons ..).mp tb).resolve_left (fun h => ub h.1)
        exact .inl ⟨[],l,t,congrArg (x::·) (congrArg (u::·) eq)⟩
    · rcases (next_cons ..).mp pb with ⟨rfl,hv⟩|tb
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hv
        obtain ⟨l,t,eq⟩ := ((next_cons ..).mp ta).resolve_left (fun h => va h.1)
        exact .inr ⟨[],l,t,congrArg (x::·) (congrArg (v::·) eq)⟩
      · rcases ih ta tb with ⟨l,s,t,eq⟩|⟨l,s,t,eq⟩
        · exact .inl ⟨x::l,s,t,congrArg (x::·) eq⟩
        · exact .inr ⟨x::l,s,t,congrArg (x::·) eq⟩

private theorem turn_at {z a y : α} (l r : List α)
    (tailp : (l ++ a::y::r).getLast?=some z) (edge : e z a = true) :
    (l ++ a::(y::r).reverse) ∈ rightMoves e (l ++ a::y::r) ∧
      (l ++ a::(y::r).reverse).getLast? = some y ∧
      edges (l ++ a::y::r) + {s(a,z)} = edges (l ++ a::(y::r).reverse) + {s(a,y)} := by
  have endr : (y::r).getLast? = some z := by simpa using tailp
  refine ⟨?_,?_,?_⟩
  · rw [rightMoves,tailp]
    exact turnsFrom_iff.mpr ⟨l,a,y::r,rfl,edge,rfl⟩
  · rw [List.reverse_cons]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      List.getLast?_append_of_ne_nil (l ++ a::r.reverse) (show [y] ≠ [] by simp)
  · have h₁ := CubicTrap.Alternating.join_edges (show (l++[a]).getLast? = some a by simp)
      (show (y::r).head? = some y from rfl)
    have h₂ := CubicTrap.Alternating.join_edges (show (l++[a]).getLast? = some a by simp)
      (show (y::r).reverse.head? = some z by rw [List.head?_reverse]; exact endr)
    simp only [List.append_assoc,List.singleton_append,reverse_edges] at h₁ h₂
    rw [h₁,h₂]; abel

private theorem can_turn {p : List α} {z a y : α} (tailp : p.getLast?=some z)
    (edge : e z a = true) (nx : Next p a y) :
    ∃ q, q ∈ rightMoves e p ∧ q.getLast? = some y ∧
      edges p + {s(a,z)} = edges q + {s(a,y)} := by
  obtain ⟨l,r,rfl⟩ := nx
  exact ⟨_,turn_at l r tailp edge⟩

private theorem exists_next {p : List α} {z a : α} (hz : p.getLast?=some z)
    (xa : a∈p) (ne : a≠z) : ∃ y, Next p a y := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem xa
  cases r with
  | nil => simp at hz; exact (ne hz).elim
  | cons y r => exact ⟨y,l,r,rfl⟩

private theorem next_used {p : List α} {a b : α} (h : Next p a b) : Uses p a b := by
  obtain ⟨l,r,rfl⟩ := h
  exact CubicTrap.Alternating.pair_mem l a b r

private theorem drop_bound {p q : List α} {a z y : α} (iv : Function.Involutive m)
    (bal : edges p+{s(a,z)} = edges q+{s(a,y)}) :
    matchCount m p ≤ matchCount m q+1 := by
  by_cases hz : m a = z <;> by_cases hy : m a = y
  · have equal : z=y := hz.symm.trans hy
    rw [←equal] at bal
    have h : edges p = edges q := add_right_cancel bal
    exact Nat.le_succ_of_le (le_of_eq (by classical unfold matchCount; rw [h]))
  · have h := matchCount_gain m iv bal hz hy
    omega
  · have h := matchCount_gain m iv bal.symm hy hz
    omega
  · have h := matchCount_neutral m iv bal hz hy
    omega

/-- Rotation-only escape with the original left end fixed. -/
def Escape (e : α → α → Bool) (m : α → α) (p : List α) (outside : α → Prop) :=
  ∃ n q y, n ≤ 2 ∧ RightRun e m (matchCount m p - 1) n p q ∧ q.getLast? = some y ∧ outside y

private theorem immediate {p : List α} {z x y : α} {out : α → Prop}
    (iv : Function.Involutive m) (hz : p.getLast? = some z) (arc : e z x = true)
    (nx : Next p x y) (outside : out y) : Escape e m p out := by
  obtain ⟨q,mv,tailq,bal⟩ := can_turn hz arc nx
  have bound := drop_bound iv bal
  exact ⟨1,q,y,by decide,RightRun.step (.start (Nat.sub_le ..)) mv (by omega),tailq,outside⟩

private theorem two_pivots {p : List α} {a u b v z : α} {out : α → Prop}
    (iv : Function.Involutive m) (sym : ∀ x y, e x y = true → e y x = true)
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true)) (hz : p.getLast? = some z)
    (zb : e z b = true) (vu : e v u = true) (mbz : m b ≠ z) (mbv : m b ≠ v)
    (ba : b ≠ a) (bv : b ≠ v)
    (eliminate : ∀ x, e u x = true → x ≠ a → x ≠ v → out x)
    (order : Precedes p a u b v) : Escape e m p out := by
  obtain ⟨l,s,t,rfl⟩ := order
  let pre := l ++ a::u::s
  have form : l ++ a :: u :: (s ++ b :: v :: t) = pre ++ b::v::t := by simp [pre]
  rw [form] at hz ⊢
  obtain ⟨move,tailq,bal⟩ := turn_at pre t hz zb
  have same := matchCount_neutral m iv bal mbz mbv
  have good := (List.nodup_append.mp nd).2.1
  have pair : ∃ c, Next (pre ++ b::v::t) u c ∧
      Next (pre ++ b::(v::t).reverse) u c ∧ c ≠ a ∧ c ≠ v := by
    cases s with
    | nil =>
      exact ⟨b,⟨l++[a],v::t,by simp [pre]⟩,⟨l++[a],(v::t).reverse,by simp [pre]⟩,ba,bv⟩
    | cons c s =>
      refine ⟨c,⟨l++[a],s++b::v::t,by simp [pre]⟩,⟨l++[a],s++b::(v::t).reverse,by simp [pre]⟩,?_,?_⟩
      · intro he; subst c
        exact (List.nodup_cons.mp good).1 (by simp)
      · intro he; subst c
        exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp good).2).2).1 (by simp)
  obtain ⟨c,old,new,ca,cv⟩ := pair
  rw [form] at legal
  have outside := eliminate c (uses_legal sym legal (next_used old)) ca cv
  obtain ⟨q,mv,tailr,bal₂⟩ := can_turn tailq vu new
  have final := drop_bound iv bal₂
  exact ⟨2,q,c,by decide,
    .step (.step (.start (Nat.sub_le ..)) move (by omega)) mv (by omega),tailr,outside⟩

theorem escape_pentagon (B : Rim e m) (iv : Function.Involutive m)
    (sym : ∀ x y, e x y = true → e y x = true) (p : List α) (nd : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) (hz : p.getLast? = some (B.f 0)) :
    (∃ x ∉ p, e (B.f 0) x = true) ∨ Escape e m p (fun x => x ∉ Set.range B.f) := by
  classical
  by_cases success : ∃ x ∉ p, e (B.f 0) x = true
  · exact .inl success
  right
  have present {x} (h : e (B.f 0) x = true) : x ∈ p := by
    by_contra absent
    exact success ⟨x,absent,h⟩
  have outside (i : Fin 5) : m (B.f i) ∉ Set.range B.f := by
    rintro ⟨j,eq⟩
    exact B.external i j eq.symm
  have distinct {i j : Fin 5} (neq : i ≠ j) : B.f i ≠ B.f j := fun h => neq (B.f.injective h)
  have mateEdge : e (B.f 0) (m (B.f 0)) = true := (B.adj ..).mpr (.inr (.inr rfl))
  by_cases use : Uses p (B.f 0) (m (B.f 0))
  · have rightEdge : e (B.f 0) (B.f 1) = true := (B.adj ..).mpr (.inr (.inl rfl))
    have leftEdge : e (B.f 0) (B.f 4) = true := (B.adj ..).mpr (.inl rfl)
    have terminal {x} (n : Next p x (B.f 0)) (mt : m (B.f 0) ≠ x) : False :=
      (not_end_of_two nd mt use (uses_symm (next_used n))).2 hz
    obtain ⟨u,nu⟩ := exists_next hz (present rightEdge) (distinct (by decide))
    obtain ⟨v,nv⟩ := exists_next hz (present leftEdge) (distinct (by decide))
    have u₂ : u = B.f 2 ∨ u ∉ Set.range B.f := by
      rcases (B.adj 1 u).mp (uses_legal sym legal (next_used nu)) with h|h|h
      · exact (terminal (h ▸ nu) (B.external 0 1)).elim
      · exact .inl h
      · exact .inr (h ▸ outside 1)
    have v₃ : v = B.f 3 ∨ v ∉ Set.range B.f := by
      rcases (B.adj 4 v).mp (uses_legal sym legal (next_used nv)) with h|h|h
      · exact .inl h
      · exact (terminal (h ▸ nv) (B.external 0 4)).elim
      · exact .inr (h ▸ outside 4)
    by_cases ueq : u ≠ B.f 2
    · exact immediate iv hz rightEdge nu (u₂.resolve_left ueq)
    have heq := not_ne_iff.mp ueq
    subst u
    by_cases veq : v ≠ B.f 3
    · exact immediate iv hz leftEdge nv (v₃.resolve_left veq)
    have heq := not_ne_iff.mp veq
    subst v

    rcases sequence_pairs (distinct (by decide)) (distinct (by decide))
      (distinct (by decide)) p nu nv with h|h
    · apply two_pivots iv sym nd legal hz leftEdge (B.adj 3 _ |>.mpr (.inl rfl))
        (B.external 4 0) (B.external 4 3) (distinct (by decide)) (distinct (by decide)) _ h
      intro t ht n₁ n₃
      rcases (B.adj 2 _).mp ht with h|h|h
      · exact (n₁ h).elim
      · exact (n₃ h).elim
      · exact h ▸ outside 2
    · apply two_pivots iv sym nd legal hz rightEdge (B.adj 2 _ |>.mpr (.inr (.inl rfl)))
        (B.external 1 0) (B.external 1 2) (distinct (by decide)) (distinct (by decide)) _ h
      intro t ht n₄ n₂
      rcases (B.adj 3 _).mp ht with h|h|h
      · exact (n₂ h).elim
      · exact (n₄ h).elim
      · exact h ▸ outside 3
  · obtain ⟨x,nx⟩ := exists_next hz (present mateEdge) (B.external 0 0)
    apply immediate iv hz mateEdge nx
    rintro ⟨j,rfl⟩
    have edge := sym _ _ (uses_legal sym legal (next_used nx))
    rcases (B.adj j _).mp edge with he|he|he
    · exact B.external 0 _ he
    · exact B.external 0 _ he
    · have same := iv.injective he
      exact use (by rw [←same] at nx; exact uses_symm (next_used nx))

end CubicTrap.PentEscape
#print axioms CubicTrap.PentEscape.escape_pentagon
