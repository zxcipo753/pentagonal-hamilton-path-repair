import Transport
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain

namespace CubicTrap.SmallPent
open Posa

variable {α : Type} [DecidableEq α]

/-- The adjacency tables are the standard outer ring, spokes and step-two inner
ring of the generalized Petersen graphs GP(n,2). -/
def gp (n : Nat) (v : Nat) : List Nat :=
  if v < n then [(v+1)%n,(v+(n-1))%n,n+v]
  else if v < 2*n then [n+((v-n+2)%n),n+((v-n+(n-2))%n),v-n] else []

def edge (nb : α → List α) (a b : α) : Bool := (nb a).contains b

/-- Explicit bounded two-ended reachability, counting rotations. -/
inductive Steps (e : α → α → Bool) (p : List α) : Nat → List α → Prop
  | start : Steps e p 0 p
  | right {d q t} : Steps e p d q → t ∈ rightMoves e q → Steps e p (d+1) t
  | left {d q t} : Steps e p d q → t ∈ rightMoves e q.reverse → Steps e p (d+1) t.reverse

omit [DecidableEq α] in
theorem Steps.reach {e : α → α → Bool} {p q d} (h : Steps e p d q) : Reach e p q := by
  induction h with
  | start => exact .start
  | right _ m ih => exact .right ih m
  | left _ m ih => exact .left ih m

def grow (nb : α → List α) (p : List α) : Bool :=
  [p.head?, p.getLast?].any fun z => z.any fun a => (nb a).any fun x => !(p.contains x)

def moves (e : α → α → Bool) (p : List α) :=
  rightMoves e p ++ (rightMoves e p.reverse).map List.reverse

def good (nb : α → List α) : Nat → List α → Bool
  | 0,p => grow nb p
  | k+1,p => grow nb p || (moves (edge nb) p).any (good nb k)

theorem good_sound (nb : α → List α) {p : List α} {k} (h : good nb k p=true) :
    ∃ d ≤ k, ∃ q, Steps (edge nb) p d q ∧
      ∃ a x, (q.head?=some a ∨ q.getLast?=some a) ∧ x ∉ q ∧ edge nb a x=true := by
  have base {q : List α} (hg : grow nb q=true) :
      ∃ a x, (q.head?=some a ∨ q.getLast?=some a) ∧ x ∉ q ∧ edge nb a x=true := by
    simp only [grow,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true] at hg
    rcases hg with lhs|rhs
    · cases hh : q.head? with
      | none => simp [hh] at lhs
      | some a =>
        simp only [hh,Option.any_some,List.any_eq_true,Bool.not_eq_true'] at lhs
        obtain ⟨x,hx,f⟩ := lhs
        exact ⟨a,x,Or.inl rfl,by simpa using f,by simpa [edge] using hx⟩
    · cases hh : q.getLast? with
      | none => simp [hh] at rhs
      | some a =>
        simp only [hh,Option.any_some,List.any_eq_true,Bool.not_eq_true'] at rhs
        obtain ⟨x,hx,f⟩ := rhs
        exact ⟨a,x,Or.inr rfl,by simpa using f,by simpa [edge] using hx⟩
  have prepend {u v t : List α} {d} (first : Steps (edge nb) u 1 v)
      (rest : Steps (edge nb) v d t) : Steps (edge nb) u (d+1) t := by
    induction rest with
    | start => exact first
    | right _ m ih => exact .right ih m
    | left _ m ih => exact .left ih m
  induction k generalizing p with
  | zero => exact ⟨0,by omega,p,.start,base h⟩
  | succ k ih =>
    rw [good,Bool.or_eq_true] at h
    rcases h with hg|hm
    · exact ⟨0,by omega,p,.start,base hg⟩
    · obtain ⟨t,mem,ht⟩ := List.any_eq_true.mp hm
      obtain ⟨d,hl,q,run,last⟩ := ih ht
      apply Exists.intro (d+1)
      refine ⟨by omega,q,prepend ?_ run,last⟩
      rcases List.mem_append.mp mem with r|l
      · exact .right .start r
      · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp l
        exact .left .start mv

/-- Enumerate simple continuations of a reversed prefix. -/
def check (nb : α → List α) (test : List α → Bool) : Nat → α → List α → Bool
  | 0, a, seen => test (a::seen).reverse
  | n+1,a,seen => (nb a).all fun b =>
      ((a::seen).contains b) || check nb test n b (a::seen)

theorem check_sound {nb : α → List α} {test : List α → Bool} {remaining : List α} {a : α}
    {seen : List α} (nd : (remaining.reverse ++ a::seen).Nodup)
    (legal : List.Chain (fun x y => edge nb x y=true) a remaining)
    (h : check nb test remaining.length a seen=true) :
    test (remaining.reverse ++ a::seen).reverse=true := by
  induction remaining generalizing a seen with
  | nil => exact h
  | cons b rest ih =>
    have step := List.chain_cons.mp legal
    have mem : b ∈ nb a := by simpa [edge] using step.1
    rw [List.length_cons,check,List.all_eq_true] at h
    have hb := h b mem
    have hn : (rest.reverse ++ b::a::seen).Nodup := by simpa using nd
    have nbseen : b ∉ a::seen := (List.nodup_cons.mp ((List.nodup_append.mp hn).2.1)).1
    simp only [List.contains_eq_mem,Bool.or_eq_true,decide_eq_true_eq] at hb
    have out := ih hn step.2 (hb.resolve_left nbseen)
    simpa using out

private theorem mapped_contains (f : α → α) (inj : Function.Injective f) (p : List α) (a : α) :
    (p.map f).contains (f a) = p.contains a := by
  apply Bool.eq_iff_iff.mpr
  simp [inj.eq_iff]

private theorem mapped_edge (nb : α → List α) {f : α → α} (inj : Function.Injective f)
    (aut : ∀ x, nb (f x)=(nb x).map f) (a b : α) :
    edge nb (f a) (f b) = edge nb a b := by simp only [edge,aut,mapped_contains f inj]

private theorem mapped_grow (nb : α → List α) {f : α → α} (inj : Function.Injective f)
    (aut : ∀ x, nb (f x)=(nb x).map f) (p : List α) :
    grow nb (p.map f) = grow nb p := by
  have h (o : Option α) :
      (o.map f).any (fun a => (nb a).any (fun x => !(p.map f).contains x)) =
      o.any (fun a => (nb a).any (fun x => !p.contains x)) := by
    cases o with
    | none => rfl
    | some a =>
      change (nb (f a)).any (fun x => !(p.map f).contains x) = _
      rw [aut,List.any_map]
      simp only [Function.comp_def,mapped_contains f inj,Option.any_some]
  simp only [grow,List.any_cons,List.any_nil,Bool.or_false,List.head?_map,List.getLast?_map,h]

private theorem mapped_right (nb : α → List α) {f : α → α} (inj : Function.Injective f)
    (aut : ∀ x, nb (f x)=(nb x).map f) (p : List α) :
    rightMoves (edge nb) (p.map f) = (rightMoves (edge nb) p).map (List.map f) := by
  simp only [rightMoves,List.getLast?_map]
  cases hz : p.getLast? with
  | none => rfl
  | some a =>
    exact map_turns _ _ _ p a (fun b _ => (mapped_edge nb inj aut a b).symm)

private theorem mapped_good (nb : α → List α) {f : α → α} (inj : Function.Injective f)
    (aut : ∀ x, nb (f x)=(nb x).map f) (k) (p : List α) :
    good nb k (p.map f) = good nb k p := by
  induction k generalizing p with
  | zero => exact mapped_grow nb inj aut p
  | succ k ih =>
    have mm : moves (edge nb) (p.map f) = (moves (edge nb) p).map (List.map f) := by
      simp [moves,mapped_right nb inj aut,←List.map_reverse,List.map_map,Function.comp_def]
    simp [good,mapped_grow nb inj aut,mm,List.any_map,Function.comp_def,ih]

private theorem mapped_check (nb : α → List α) {f : α → α} (inj : Function.Injective f)
    (aut : ∀ x, nb (f x)=(nb x).map f) (k d a) (seen : List α) :
    check nb (good nb k) d (f a) (seen.map f) = check nb (good nb k) d a seen := by
  induction d generalizing a seen with
  | zero =>
    change good nb k ((a::seen).map f).reverse=good nb k (a::seen).reverse
    rw [← List.map_reverse,mapped_good nb inj aut]
  | succ d ih =>
    simp only [check,aut,List.all_map,Function.comp_def]
    congr 1
    funext b
    change (((a::seen).map f).contains (f b) || check nb (good nb k) d (f b) ((a::seen).map f)) = _
    rw [ih,mapped_contains f inj]

/-- Simultaneously rotate the inner and the outer vertices by one. -/
def rot (n v : Nat) :=
  if v < n then (v+1)%n else if v < 2*n then n+((v-n+1)%n) else v

private theorem rotate_check {n k d} (inj : Function.Injective (rot n))
    (aut : ∀ x, gp n (rot n x)=(gp n x).map (rot n)) {a} :
    check (gp n) (good (gp n) k) d (rot n a) []=check (gp n) (good (gp n) k) d a [] :=
  mapped_check _ inj aut _ _ _ []

private theorem certificate {n k} (bounded : ∀ a < 2*n,
    check (gp n) (good (gp n) k) (2*n-2) a []=true) {p : List Nat}
    (inRange : ∀ a ∈ p, a<2*n) (nd : p.Nodup) (legal : p.Chain' (fun a b => edge (gp n) a b=true))
    (len : p.length+1=2*n) (npos : 2 ≤ n) : good (gp n) k p=true := by
  cases p with
  | nil => simp at len; omega
  | cons a t =>
    have sz : t.length=2*n-2 := by simp at len; omega
    have h := check_sound (test:=good (gp n) k) (seen:=[]) (a:=a) (remaining:=t)
      (by simpa using (List.nodup_reverse.mpr nd)) legal
      (sz ▸ bounded a (inRange a (List.mem_cons_self)))
    simpa using h


private def predRing (n v : Nat) :=
  if v < n then (v+n-1)%n else if v < 2*n then n+((v-n+n-1)%n) else v

private theorem symmetry (n : Nat) (small : ∀ i : Fin (2*n),
    predRing n (rot n i.val)=i.val ∧ gp n (rot n i.val)=(gp n i.val).map (rot n)) :
    Function.Injective (rot n) ∧ ∀ x, gp n (rot n x)=(gp n x).map (rot n) := by
  have h (i : Nat) : predRing n (rot n i)=i ∧ gp n (rot n i)=(gp n i).map (rot n) := by
    by_cases hi : i < 2*n
    · exact small ⟨i,hi⟩
    · have big : ¬i<n := by omega
      simp [rot,predRing,gp,big,hi]
  exact ⟨(fun {a b} eqv => (h a).1.symm.trans ((congrArg (predRing n) eqv).trans (h b).1)),fun x => (h x).2⟩

private theorem allStarts (n k : Nat)
    (small : ∀ i : Fin (2*n), predRing n (rot n i.val)=i.val ∧ gp n (rot n i.val)=(gp n i.val).map (rot n))
    (coverage : ∀ i : Fin (2*n), ∃ side : Bool, ∃ j : Fin n, (rot n)^[j.val] (if side then n else 0)=i.val)
    (outer : check (gp n) (good (gp n) k) (2*n-2) 0 []=true)
    (inner : check (gp n) (good (gp n) k) (2*n-2) n []=true) :
    ∀ a < 2*n, check (gp n) (good (gp n) k) (2*n-2) a []=true := by
  obtain ⟨inj,aut⟩ := symmetry n small
  intro a ha
  obtain ⟨s,j,hj⟩ := coverage ⟨a,ha⟩
  change (rot n)^[j.val] (if s then n else 0)=a at hj
  rw [← hj]
  have h (t b : Nat) : check (gp n) (good (gp n) k) (2*n-2) ((rot n)^[t] b) [] =
      check (gp n) (good (gp n) k) (2*n-2) b [] := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',rotate_check inj aut,ih]
  rw [h]
  cases s <;> assumption

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem petOuter : check (gp 5) (good (gp 5) 1) 8 0 []=true := by decide
private theorem petInner : check (gp 5) (good (gp 5) 1) 8 5 []=true := by decide

/-- Every nine-vertex Petersen path repairs in at most one two-ended rotation. -/
theorem petersen (p : List Nat) (vertices : ∀ a ∈ p, a<10) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp 5) a b=true)) (length : p.length=9) :
    ∃ d ≤ 1, ∃ q, Steps (edge (gp 5)) p d q ∧
      ∃ a x, (q.head?=some a ∨ q.getLast?=some a) ∧ x ∉ q ∧ edge (gp 5) a x=true :=
  good_sound _ (certificate (allStarts 5 1 (by decide) (by decide) petOuter petInner)
    vertices nd path (by omega) (by decide))

/-- Canonical DFS leaf order so move witnesses can be encoded by one integer per path. -/
private def paths (nb : α → List α) : Nat → α → List α → List (List α)
  | 0,a,seen => [(a::seen).reverse]
  | n+1,a,seen => (nb a).flatMap fun b =>
      if (a::seen).contains b then [] else paths nb n b (a::seen)

private theorem paths_all (nb : α → List α) (test : List α → Bool) (d a) (seen : List α) :
    (paths nb d a seen).all test = check nb test d a seen := by
  induction d generalizing a seen with
  | zero => simp [paths,check]
  | succ d ih =>
    simp only [paths, List.all_flatMap,check]
    congr 1
    funext b
    cases h : (a::seen).contains b <;> simp [h,ih]

/-- Positive code 1+i+6j selects rotation number i then continues with code j. -/
private def play (nb : α → List α) : Nat → Nat → List α → Bool
  | _,0,p => grow nb p
  | 0,_+1,_ => false
  | k+1,c+1,p => ((moves (edge nb) p)[c%6]?).any (play nb k (c/6))

private theorem play_valid (nb : α → List α) {k c p} (h : play nb k c p=true) : good nb k p=true := by
  induction k generalizing p c with
  | zero => cases c with
    | zero => exact h
    | succ c => contradiction
  | succ k ih =>
    rw [good,Bool.or_eq_true]
    cases c with
    | zero => exact Or.inl h
    | succ c =>
      right
      cases hh : (moves (edge nb) p)[c%6]? with
      | none => simp [play,hh] at h
      | some q =>
        exact List.any_eq_true.mpr ⟨q,List.mem_of_getElem? hh,ih (by simpa [play,hh] using h)⟩

private def paired (nb : α → List α) (k : Nat) : List (List α) → List Nat → Bool
  | [], [] => true
  | p::ps,c::cs => play nb k c p && paired nb k ps cs
  | _, _ => false

private theorem paired_check (nb : α → List α) (k) {d a} {seen : List α} {codes}
    (verified : paired nb k (paths nb d a seen) codes=true) : check nb (good nb k) d a seen=true := by
  rw [←paths_all]
  generalize paths nb d a seen=ps at *
  induction ps generalizing codes with
  | nil => simp
  | cons p ps ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      simp only [paired,Bool.and_eq_true] at verified
      simp only [List.all_cons,Bool.and_eq_true]
      exact ⟨play_valid nb verified.1,ih verified.2⟩

private theorem checkThree {nb : α → List α} {test : List α → Bool} {n a b c d} {seen : List α}
    (adj : nb a=[b,c,d])
    (hb : b ∉ a::seen → check nb test n b (a::seen)=true)
    (hc : c ∉ a::seen → check nb test n c (a::seen)=true)
    (hd : d ∉ a::seen → check nb test n d (a::seen)=true) : check nb test (n+1) a seen=true := by
  rw [check,adj,List.all_eq_true]
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  have branch (v : α) (next : v ∉ a::seen → check nb test n v (a::seen)=true) :
      ((a::seen).contains v || check nb test n v (a::seen))=true := by
    by_cases h : v∈a::seen
    · simp [h]
    · simp [h,next h]
  rcases hx with rfl|rfl|rfl
  · exact branch _ hb
  · exact branch _ hc
  · exact branch _ hd

private theorem c_0_1_2 : check (gp 10) (good (gp 10) 3) 16 2 [1,0]=true :=
  paired_check _ _ (codes:=[0,0,0,2,0,0,0,0,0,5,1,0,13,0,10,2,62,10,0,0,0,1,16,8,13,0,5,5,5,13,5,2,31,4,31,0,0,0,0,0,2,2,0,0,2,2,0,0,0,0,0,0,0,0,0,0,8,1,31,175,2,4,2,25,4,0,0,0,5,5,1,5,1,0,29,43,2,7,0,0,0,2,25,1,31,151,0,0,0,0,0,0]) (by decide +kernel)

private theorem c_0_1_11 : check (gp 10) (good (gp 10) 3) 16 11 [1,0]=true :=
  paired_check _ _ (codes:=[0,0,0,62,2,10,10,13,8,16,1,0,0,13,2,0,0,0,0,0,0,0,5,1,0,0,31,2,4,31,5,13,5,5,5,0,0,0,0,2,0,2,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,5,1,5,5,1,25,2,4,4,0,0,0,1,31,8,175,2,151,1,31,25,2,7,2,43,29,0,0,0,0,0,0,0,0,0]) (by decide +kernel)

private theorem c_0_1 : check (gp 10) (good (gp 10) 3) 17 1 [0]=true :=
  checkThree (b:=2) (c:=0) (d:=11) (by decide)
    (fun _ => c_0_1_2) (fun h => False.elim (h (by decide))) (fun _ => c_0_1_11)

private theorem c_0_9_8 : check (gp 10) (good (gp 10) 3) 16 8 [9,0]=true :=
  paired_check _ _ (codes:=[0,0,0,0,2,0,0,0,1,5,0,0,0,0,0,62,10,2,10,0,13,1,16,8,0,13,0,0,0,0,0,2,2,0,0,2,0,2,0,5,5,5,13,31,2,4,31,5,0,0,0,4,25,2,4,1,31,8,175,2,1,5,0,5,5,1,0,0,0,0,0,0,2,25,151,1,31,29,2,43,7,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel)

private theorem c_0_9_19 : check (gp 10) (good (gp 10) 3) 16 19 [9,0]=true :=
  paired_check _ _ (codes:=[0,0,0,0,0,0,0,0,0,1,5,1,5,5,0,0,0,4,25,2,4,2,175,1,31,8,0,0,0,0,0,0,25,151,1,31,2,7,29,2,43,0,0,0,0,0,0,10,62,2,10,0,13,8,1,16,0,13,5,1,0,0,0,0,0,0,2,0,0,0,0,2,0,2,0,0,0,2,2,0,0,0,0,4,31,2,31,5,5,5,5,13]) (by decide +kernel)

private theorem c_0_9 : check (gp 10) (good (gp 10) 3) 17 9 [0]=true :=
  checkThree (b:=0) (c:=8) (d:=19) (by decide)
    (fun h => False.elim (h (by decide))) (fun _ => c_0_9_8) (fun _ => c_0_9_19)

private theorem c_0_10_12 : check (gp 10) (good (gp 10) 3) 16 12 [10,0]=true :=
  paired_check _ _ (codes:=[0,0,2,0,2,0,0,2,0,2,0,0,0,5,5,5,13,31,2,4,31,5,0,0,5,1,0,0,0,0,0,0,2,0,62,10,2,10,0,0,0,0,13,16,1,8,13,0,0,0,0,0,0,0,0,0,5,5,1,0,1,5,2,1,31,8,175,0,0,0,4,25,2,4,0,0,0,0,0,0,2,1,31,151,25,0,0,0,43,2,29,7]) (by decide +kernel)

private theorem c_0_10_18 : check (gp 10) (good (gp 10) 3) 16 18 [10,0]=true :=
  paired_check _ _ (codes:=[0,0,0,0,0,2,0,2,0,0,2,0,2,31,31,2,4,5,5,5,5,13,0,13,8,16,1,62,2,10,10,0,0,0,13,0,0,0,0,5,1,0,0,0,2,0,0,0,0,0,0,0,0,0,2,31,1,151,25,0,0,0,7,43,2,29,5,5,1,1,5,0,2,31,1,8,175,0,0,0,25,2,4,4,0,0,0,0,0,0,0,0]) (by decide +kernel)

private theorem c_0_10 : check (gp 10) (good (gp 10) 3) 17 10 [0]=true :=
  checkThree (b:=12) (c:=18) (d:=0) (by decide)
    (fun _ => c_0_10_12) (fun _ => c_0_10_18) (fun h => False.elim (h (by decide)))

private theorem c_0 : check (gp 10) (good (gp 10) 3) 18 0 []=true :=
  checkThree (b:=1) (c:=9) (d:=10) (by decide)
    (fun _ => c_0_1) (fun _ => c_0_9) (fun _ => c_0_10)

private theorem c_10_12_14 : check (gp 10) (good (gp 10) 3) 16 14 [12,10]=true :=
  paired_check _ _ (codes:=[0,0,0,7,29,2,43,2,25,151,31,1,0,0,0,0,0,0,0,0,0,4,2,25,4,175,8,31,1,2,1,5,5,0,1,5,0,0,0,0,0,0,0,0,13,0,8,1,16,13,0,10,2,10,62,0,0,0,0,0,0,2,0,0,0,0,5,1,0,0,0,0,2,2,0,0,2,2,0,0,0,0,0,5,31,4,2,31,13,5,5,5]) (by decide +kernel)

private theorem c_10_12_2 : check (gp 10) (good (gp 10) 3) 16 2 [12,10]=true :=
  paired_check _ _ (codes:=[13,5,5,5,5,31,2,31,4,2,0,2,0,0,2,0,2,0,0,0,0,0,0,0,0,2,0,0,0,0,1,5,0,0,0,13,0,16,1,8,13,0,0,0,10,2,62,10,0,0,0,0,0,0,43,2,29,7,0,0,0,31,1,151,25,2,8,31,1,175,2,4,2,25,4,0,0,0,5,1,0,5,5,1,0,0,0,0,0,0,0,0]) (by decide +kernel)

private theorem c_10_12 : check (gp 10) (good (gp 10) 3) 17 12 [10]=true :=
  checkThree (b:=14) (c:=10) (d:=2) (by decide)
    (fun _ => c_10_12_14) (fun h => False.elim (h (by decide))) (fun _ => c_10_12_2)

private theorem c_10_18_16 : check (gp 10) (good (gp 10) 3) 16 16 [18,10]=true :=
  paired_check _ _ (codes:=[0,0,0,4,4,2,25,2,175,8,1,31,0,1,5,1,5,5,0,0,0,29,2,43,7,25,151,1,31,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,2,0,2,0,0,0,0,13,5,5,5,5,4,2,31,31,0,13,0,0,0,10,10,2,62,1,16,8,13,0,0,0,1,5,0,0,0,0,0,2,0,0]) (by decide +kernel)

private theorem c_10_18_8 : check (gp 10) (good (gp 10) 3) 16 8 [18,10]=true :=
  paired_check _ _ (codes:=[0,0,0,0,0,0,0,0,0,29,43,2,7,2,25,31,1,151,5,1,0,1,5,5,175,8,31,1,2,4,4,2,25,0,0,0,0,0,0,0,0,0,0,0,13,5,5,5,5,31,4,2,31,2,0,2,0,0,2,0,2,0,0,0,0,0,0,13,0,1,16,8,13,0,0,0,10,10,2,62,0,0,0,2,0,0,1,5,0,0,0,0]) (by decide +kernel)

private theorem c_10_18 : check (gp 10) (good (gp 10) 3) 17 18 [10]=true :=
  checkThree (b:=10) (c:=16) (d:=8) (by decide)
    (fun h => False.elim (h (by decide))) (fun _ => c_10_18_16) (fun _ => c_10_18_8)

private theorem c_10_0_1 : check (gp 10) (good (gp 10) 3) 16 1 [0,10]=true :=
  paired_check _ _ (codes:=[0,0,0,0,0,0,0,0,0,0,0,7,43,2,29,31,1,151,25,2,0,0,0,0,0,0,1,5,5,0,5,1,2,175,8,31,1,4,2,25,4,0,0,0,0,0,0,1,5,0,0,0,0,2,0,0,13,0,8,16,1,13,0,10,2,10,62,0,0,0,5,31,4,2,31,5,5,5,13,0,0,0,0,2,0,2,0,2,0,2,0,0]) (by decide +kernel)

private theorem c_10_0_9 : check (gp 10) (good (gp 10) 3) 16 9 [0,10]=true :=
  paired_check _ _ (codes:=[0,0,0,0,0,0,0,0,151,31,1,25,2,7,2,43,29,0,0,0,0,0,0,0,0,0,4,25,2,4,0,0,0,2,175,31,1,8,1,5,5,5,1,0,31,4,31,2,5,13,5,5,5,0,0,0,0,2,0,2,0,0,0,2,2,0,0,0,0,1,5,0,2,0,0,0,0,0,13,8,16,1,0,10,62,2,10,0,0,0,13,0]) (by decide +kernel)

private theorem c_10_0 : check (gp 10) (good (gp 10) 3) 17 0 [10]=true :=
  checkThree (b:=1) (c:=9) (d:=10) (by decide)
    (fun _ => c_10_0_1) (fun _ => c_10_0_9) (fun h => False.elim (h (by decide)))

private theorem c_10 : check (gp 10) (good (gp 10) 3) 18 10 []=true :=
  checkThree (b:=12) (c:=18) (d:=0) (by decide)
    (fun _ => c_10_12) (fun _ => c_10_18) (fun _ => c_10_0)

/-- Every nineteen-vertex dodecahedral path repairs in at most three rotations. -/
theorem dodecahedron (p : List Nat) (vertices : ∀ a ∈ p, a<20) (nd : p.Nodup)
    (path : p.Chain' (fun a b => edge (gp 10) a b=true)) (length : p.length=19) :
    ∃ d ≤ 3, ∃ q, Steps (edge (gp 10)) p d q ∧
      ∃ a x, (q.head?=some a ∨ q.getLast?=some a) ∧ x ∉ q ∧ edge (gp 10) a x=true :=
  good_sound _ (certificate (allStarts 10 3 (by decide) (by decide) c_0 c_10)
    vertices nd path (by omega) (by decide))

end CubicTrap.SmallPent
#print axioms CubicTrap.SmallPent.petersen
#print axioms CubicTrap.SmallPent.dodecahedron
