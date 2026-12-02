import FinitePentRepair
import ReachPath
import Mathlib.Data.Finset.Card

namespace CubicTrap.SmallPent

variable {α : Type} [DecidableEq α]
open Posa

def CanAttach (nb : α → List α) (p : List α) :=
  ∃ a x, (p.head?=some a ∨ p.getLast?=some a) ∧ x ∉ p ∧ edge nb a x=true

private theorem grow_of_attach {nb : α → List α} {p : List α} (h : CanAttach nb p) :
    grow nb p=true := by
  obtain ⟨a,x,side,fresh,adj⟩ := h
  have yes : (nb a).any (fun y => !p.contains y)=true :=
    List.any_eq_true.mpr ⟨x,by simpa [edge] using adj,by simpa using fresh⟩
  simp only [grow,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true]
  rcases side with lhs|rhs
  · exact Or.inl (by rw [lhs]; exact yes)
  · exact Or.inr (by rw [rhs]; exact yes)

private theorem steps_back {nb : α → List α} {p q d} (st : Steps (edge nb) p d q)
    (k : Nat) (right : good nb k q=true) : good nb (k+d) p=true := by
  induction st generalizing k with
  | start => exact right
  | @right d x y run rot ih =>
    have ok : good nb (k+1) x = true := by
      rw [good,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨y,List.mem_append_left _ rot,right⟩)
    exact (show k+(d+1)=(k+1)+d by omega) ▸ ih (k+1) ok
  | @left d x y run rot ih =>
    have ok : good nb (k+1) x = true := by
      rw [good,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨y.reverse,
        List.mem_append_right _ (List.mem_map.mpr ⟨y,rot,rfl⟩),right⟩)
    exact (show k+(d+1)=(k+1)+d by omega) ▸ ih (k+1) ok

private theorem no_shorter {nb : α → List α} {p k} (bad : good nb k p = false) :
    ¬ ∃ d ≤ k, ∃ q, Steps (edge nb) p d q ∧ CanAttach nb q := by
  rintro ⟨d,le,q,st,ext⟩
  have hg := grow_of_attach ext
  have hg' : good nb (k-d) q=true := by
    cases k-d with
    | zero => exact hg
    | succ n => simp [good,hg]
  have impossible := steps_back st _ hg'
  rw [Nat.sub_add_cancel le,bad] at impossible
  contradiction

def petSharp : List Nat := [0,1,2,3,8,5,7,9,4]
def dodecSharp : List Nat := [0,1,2,3,4,14,12,10,18,16,6,7,8,9,19,17,15,13,11]

theorem petersen_sharp :
    (∀ a ∈ petSharp, a<10) ∧ petSharp.Nodup ∧
    petSharp.Chain' (fun a b => edge (gp 5) a b=true) ∧ petSharp.length=9 ∧
    ¬ ∃ d ≤ 0, ∃ q, Steps (edge (gp 5)) petSharp d q ∧ CanAttach (gp 5) q := by
  refine ⟨?_,by decide,by decide,by decide,no_shorter (by decide)⟩
  intro a ha
  have h := List.all_eq_true.mp (by decide : petSharp.all (fun x => x < 10)=true) a ha
  simpa using h

theorem dodecahedron_sharp :
    (∀ a ∈ dodecSharp, a<20) ∧ dodecSharp.Nodup ∧
    dodecSharp.Chain' (fun a b => edge (gp 10) a b=true) ∧ dodecSharp.length=19 ∧
    ¬ ∃ d ≤ 2, ∃ q, Steps (edge (gp 10)) dodecSharp d q ∧ CanAttach (gp 10) q := by
  refine ⟨?_,by decide,by decide,by decide,no_shorter (by decide)⟩
  intro a ha
  have h := List.all_eq_true.mp (by decide : dodecSharp.all (fun x => x < 20)=true) a ha
  simpa using h



/-- A spanning ordering of precisely the labelled host vertices 0 through N-1. -/
def Spans (n : Nat) (p : List Nat) : Prop :=
  p.Nodup ∧ p.Chain' (fun a b => edge (gp n) a b=true) ∧ ∀ x, x∈p ↔ x<2*n

private theorem gp_range {n a x : Nat} (he : edge (gp n) a x=true) : x<2*n := by
  have h : x∈gp n a := by simpa [edge] using he
  by_cases outer : a<n
  · simp [gp,outer] at h
    have lo := Nat.mod_lt (a+1) (by omega : 0<n)
    have hi := Nat.mod_lt (a+(n-1)) (by omega : 0<n)
    omega
  · by_cases inner : a<2*n
    · simp [gp,outer,inner] at h
      have lo := Nat.mod_lt (a-n+2) (by omega : 0<n)
      have hi := Nat.mod_lt (a-n+(n-2)) (by omega : 0<n)
      omega
    · simp [gp,outer,inner] at h

private theorem gp_sym {n} (test : ∀ i j : Fin (2*n), edge (gp n) i.val j.val=edge (gp n) j.val i.val) :
    ∀ a b, edge (gp n) a b=true → edge (gp n) b a=true := by
  intro a b h
  have ha : a<2*n := by
    by_contra! bad
    have ha' : ¬a<n := by omega
    simp [edge,gp,ha',show ¬a<2*n by omega] at h
  exact (test ⟨a,ha⟩ ⟨b,gp_range h⟩).symm.trans h

private theorem spans_of_card {n} {p : List Nat} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => edge (gp n) a b=true)) (len : p.length=2*n)
    (range : ∀ x∈p, x<2*n) : Spans n p := by
  have sub : p.toFinset ⊆ Finset.range (2*n) := fun x hx =>
    Finset.mem_range.mpr (range x (List.mem_toFinset.mp hx))
  have eqs : p.toFinset=Finset.range (2*n) := Finset.eq_of_subset_of_card_le sub
    (by simp [List.toFinset_card_of_nodup nd,len])
  refine ⟨nd,legal,fun x => ?_⟩
  exact (List.mem_toFinset.symm.trans (eqs ▸ Finset.mem_range))

private theorem attach_spans {n} (sym : ∀ a b, edge (gp n) a b=true → edge (gp n) b a=true)
    {q : List Nat} {x a : Nat} (qRange : ∀ z∈q, z<2*n) (nq : q.Nodup)
    (lq : q.Chain' (fun a b => edge (gp n) a b=true)) (length : q.length+1=2*n)
    (hside : q.head?=some a ∨ q.getLast?=some a) (fresh : x∉q) (adj : edge (gp n) a x=true) :
    Spans n (x::q) ∨ Spans n (q++[x]) := by
  have xr := gp_range adj
  rcases hside with head|last
  · left
    apply spans_of_card (List.nodup_cons.mpr ⟨fresh,nq⟩)
    · apply List.chain'_cons'.mpr
      exact ⟨fun b hb => (Option.some.inj (head.symm.trans hb)) ▸ sym _ _ adj,lq⟩
    · simpa using length
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact xr
      · exact qRange _ hv
  · right
    have nn : (q++[x]).Nodup := by simpa [List.nodup_append,nq] using fresh
    apply spans_of_card nn
    · apply List.Chain'.append lq (by simp)
      intro a' ha' b hb
      have h1 : a'=a := Option.some.inj (ha'.symm.trans last)
      have h2 : x=b := Option.some.inj hb
      simpa [h1,← h2] using adj
    · simpa using length
    · intro v hv
      rcases List.mem_append.mp hv with vv|vv
      · exact qRange _ vv
      · simpa [List.mem_singleton.mp vv] using xr

theorem completion_of_repair {n k} (sym : ∀ a b, edge (gp n) a b=true → edge (gp n) b a=true)
    {p : List Nat} (vertices : ∀ a∈p, a<2*n) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp n) a b=true)) (length : p.length+1=2*n)
    (repair : ∃ d≤k, ∃ q, Steps (edge (gp n)) p d q ∧ CanAttach (gp n) q) :
    ∃ d≤k, ∃ q x, Steps (edge (gp n)) p d q ∧ x∉p ∧ (Spans n (x::q) ∨ Spans n (q++[x])) := by
  obtain ⟨d,bound,q,h,a,x,hside,fresh,adj⟩ := repair
  have perm := Posa.reach_perm h.reach
  have nq := perm.nodup_iff.mpr nd
  have lq := PosaExchange.reach_path sym path h.reach
  have qRange (z) (mem : z∈q) : z<2*n := vertices z (perm.mem_iff.mp mem)
  refine ⟨d,bound,q,x,h,fun mem => fresh (perm.mem_iff.mpr mem),?_⟩
  exact attach_spans sym qRange nq lq (by simpa [perm.length_eq] using length) hside fresh adj

/-- A single repair witness with both the specified hole at its accessible end
and the full resulting Hamilton ordering. -/
private theorem named_completion {n k} (sym : ∀ a b, edge (gp n) a b=true → edge (gp n) b a=true)
    {p : List Nat} {hole : Nat} (vertices : ∀ a∈p, a<2*n)
    (support : ∀ a<2*n, a∈p ↔ a≠hole) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp n) a b=true)) (length : p.length+1=2*n)
    (repair : ∃ d≤k, ∃ q, Steps (edge (gp n)) p d q ∧ CanAttach (gp n) q) :
    ∃ d≤k, ∃ q a, Steps (edge (gp n)) p d q ∧
      (q.head?=some a ∨ q.getLast?=some a) ∧ edge (gp n) a hole=true ∧
        (Spans n (hole::q) ∨ Spans n (q++[hole])) := by
  obtain ⟨d,bound,q,h,a,x,hs,fresh,adj⟩ := repair
  have perm := Posa.reach_perm h.reach
  have eqh : x=hole := by
    by_contra ne
    exact fresh (perm.mem_iff.mpr ((support x (gp_range adj)).mpr ne))
  subst x
  have hcard : q.length+1=2*n := by simpa [perm.length_eq] using length
  have qrange (a) (ha : a∈q) := vertices a (perm.mem_iff.mp ha)
  exact ⟨d,bound,q,a,h,hs,adj,attach_spans sym qrange (perm.nodup_iff.mpr nd)
    (PosaExchange.reach_path sym path h.reach) hcard hs fresh adj⟩

theorem petersen_named_hole (p : List Nat) (hole : Fin 10) (vertices : ∀ a∈p, a<10)
    (support : ∀ a<10, a∈p ↔ a≠hole.val) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp 5) a b=true)) (length : p.length=9) :
    ∃ d≤1, ∃ q a, Steps (edge (gp 5)) p d q ∧
      (q.head?=some a ∨ q.getLast?=some a) ∧ edge (gp 5) a hole.val=true ∧
      (Spans 5 (hole.val::q) ∨ Spans 5 (q++[hole.val])) :=
  named_completion (gp_sym (by decide)) vertices support nd path (by omega)
    (petersen p vertices nd path length)

theorem dodecahedron_named_hole (p : List Nat) (hole : Fin 20) (vertices : ∀ a∈p, a<20)
    (support : ∀ a<20, a∈p ↔ a≠hole.val) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp 10) a b=true)) (length : p.length=19) :
    ∃ d≤3, ∃ q a, Steps (edge (gp 10)) p d q ∧
      (q.head?=some a ∨ q.getLast?=some a) ∧ edge (gp 10) a hole.val=true ∧
      (Spans 10 (hole.val::q) ∨ Spans 10 (q++[hole.val])) :=
  named_completion (gp_sym (by decide)) vertices support nd path (by omega)
    (dodecahedron p vertices nd path length)

end CubicTrap.SmallPent
#print axioms CubicTrap.SmallPent.petersen_sharp
#print axioms CubicTrap.SmallPent.dodecahedron_sharp
#print axioms CubicTrap.SmallPent.petersen_named_hole
#print axioms CubicTrap.SmallPent.dodecahedron_named_hole
