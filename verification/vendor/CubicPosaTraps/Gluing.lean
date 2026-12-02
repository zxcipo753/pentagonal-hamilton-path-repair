import Mathlib.Data.List.Basic

/-! Two-ended Pósa rotation and a gluing lemma for rooted paths. -/
namespace Posa

variable {V : Type*}

/-- Pivot at a neighbour of the moving end and reverse the suffix after it.
Pivoting at the predecessor contributes only the unchanged path. -/
def turnsFrom (edge : V → V → Bool) (z : V) : List V → List (List V)
  | [] => []
  | x :: xs =>
    (if edge z x then [x :: xs.reverse] else []) ++
      (turnsFrom edge z xs).map (x :: ·)

def rightMoves (edge : V → V → Bool) (p : List V) : List (List V) :=
  match p.getLast? with
  | none => []
  | some z => turnsFrom edge z p

/-- Paths reachable by finitely many rotations, moving either end. -/
inductive Reach (edge : V → V → Bool) (seed : List V) : List V → Prop where
  | start : Reach edge seed seed
  | right {p q} : Reach edge seed p → q ∈ rightMoves edge p → Reach edge seed q
  | left {p q} : Reach edge seed p → q ∈ rightMoves edge p.reverse → Reach edge seed q.reverse

/-- Every neighbour of the right endpoint is already in the path. -/
def Sealed (edge : V → V → Bool) (p : List V) : Prop :=
  ∀ z ∈ p.getLast?, ∀ x, edge z x = true → x ∈ p

/-- Neither endpoint can extend after any number of rotations. -/
def Trapped (edge : V → V → Bool) (seed : List V) : Prop :=
  ∀ q, Reach edge seed q → Sealed edge q ∧ Sealed edge q.reverse

theorem turnsFrom_iff {e : V → V → Bool} {z : V} {p q : List V} :
    q ∈ turnsFrom e z p ↔ ∃ left x right,
    p = left ++ x :: right ∧ e z x = true ∧ q = left ++ x :: right.reverse := by
  induction p generalizing q with
  | nil => simp [turnsFrom]
  | cons a p ih =>
    constructor
    · intro h
      simp only [turnsFrom, List.mem_append, List.mem_map] at h
      rcases h with h|⟨t, ht, rfl⟩
      · split at h
        next he =>
          have : q = a :: p.reverse := by simpa using h
          exact ⟨[], a, p, rfl, he, this⟩
        next => simp at h
      · obtain ⟨l,x,r,hl,hx,ht⟩ := ih.mp ht
        exact ⟨a::l,x,r,congrArg (a :: ·) hl,hx,congrArg (a :: ·) ht⟩
    · rintro ⟨l,x,r,hl,hx,rfl⟩
      rcases l with _|⟨b,l⟩
      · cases hl
        simp [turnsFrom,hx]
      · cases hl
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨l ++ x :: r.reverse, ih.mpr ⟨l,x,r,rfl,hx,rfl⟩,rfl⟩)

private theorem turns_prefix (e : V → V → Bool) (z : V) (frontPart tail : List V)
    (hn : ∀ x ∈ frontPart, e z x ≠ true) :
    turnsFrom e z (frontPart ++ tail) = (turnsFrom e z tail).map (frontPart ++ ·) := by
  induction frontPart with
  | nil => simp
  | cons a as ih =>
    have ha := hn a (.head _)
    have hrest : ∀ x ∈ as, e z x ≠ true := fun x hx => hn x (.tail _ hx)
    simp [turnsFrom,ha,ih hrest,List.map_map,Function.comp_def]

private theorem last_append_right (a b : List V) (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? := by
  rcases List.eq_nil_or_concat b with h|⟨l,v,rfl⟩
  · contradiction
  · simp [List.concat_eq_append,List.append_assoc]

private theorem restrict_moves (e : V → V → Bool) (front back : List V) (hback : back ≠ [])
    (hs : Sealed e back) (dis : ∀ x ∈ front, x ∉ back) :
    rightMoves e (front ++ back) = (rightMoves e back).map (front ++ ·) := by
  simp only [rightMoves,last_append_right _ _ hback]
  split
  · simp
  next z hz => exact turns_prefix _ _ _ _ (fun x hx hex => dis x hx (hs z hz x hex))

private theorem sealed_append (e : V → V → Bool) (front back : List V) (hback : back ≠ [])
    (hs : Sealed e back) : Sealed e (front ++ back) := by
  intro z hz x hx
  rw [last_append_right _ _ hback] at hz
  exact List.mem_append_right _ (hs z hz x hx)

/-- Two sealed families can be joined at their fixed ends. The optional middle
word may describe the internal vertices of a connecting path. The graph edges
and simplicity of the initial joined path may be verified separately. -/
theorem join_trapped (edge : V → V → Bool) (A B : List (List V)) (mid : List V)
    (ha0 : ∀ a ∈ A, a ≠ []) (hb0 : ∀ b ∈ B, b ≠ [])
    (haClosed : ∀ a ∈ A, ∀ t ∈ rightMoves edge a, t ∈ A)
    (hbClosed : ∀ b ∈ B, ∀ t ∈ rightMoves edge b, t ∈ B)
    (haSeal : ∀ a ∈ A, Sealed edge a) (hbSeal : ∀ b ∈ B, Sealed edge b)
    (hab : ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ a, x ∉ b)
    (hma : ∀ x ∈ mid, ∀ a ∈ A, x ∉ a) (hmb : ∀ x ∈ mid, ∀ b ∈ B, x ∉ b)
    {a b : List V} (ha : a ∈ A) (hb : b ∈ B) :
    Trapped edge (a.reverse ++ mid ++ b) := by
  intro q hq
  have repr : ∃ a ∈ A, ∃ b ∈ B, q = a.reverse ++ mid ++ b := by
    induction hq with
    | start => exact ⟨a,ha,b,hb,rfl⟩
    | right _ ht ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := ih
      rw [restrict_moves edge _ _ (hb0 _ hb) (hbSeal _ hb)] at ht
      · obtain ⟨b',hb',rfl⟩ := List.mem_map.mp ht
        exact ⟨a,ha,b',hbClosed _ hb _ hb',rfl⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact hab _ ha _ hb _ (List.mem_reverse.mp hx)
        · exact hmb _ hx _ hb
    | left _ ht ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := ih
      rw [show (a.reverse ++ mid ++ b).reverse = (b.reverse ++ mid.reverse) ++ a by simp] at ht
      rw [restrict_moves edge _ _ (ha0 _ ha) (haSeal _ ha)] at ht
      · obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ht
        exact ⟨a',haClosed _ ha _ ha',b,hb,by simp⟩
      · intro x hx hxa
        rcases List.mem_append.mp hx with hx|hx
        · exact hab _ ha _ hb x hxa (List.mem_reverse.mp hx)
        · exact hma _ (List.mem_reverse.mp hx) _ ha hxa
  obtain ⟨u,hu,v,hv,rfl⟩ := repr
  constructor
  · exact sealed_append _ _ _ (hb0 _ hv) (hbSeal _ hv)
  · rw [show (u.reverse ++ mid ++ v).reverse = (v.reverse ++ mid.reverse) ++ u by simp]
    exact sealed_append _ _ _ (ha0 _ hu) (haSeal _ hu)

end Posa
