import CrossingInsertion
namespace CubicTrap.PentagonFactor.NatPathCheck
open Posa PosaExchange Alternating SharpRepair
abbrev Nbr := Nat → List Nat
def edge (N : Nbr) (x y : Nat) := decide (y ∈ N x ∧ x ∈ N y)

private def leaves (N : Nbr) (v mask : Nat) (hint : List Nat) :=
  hint.filter fun x => mask.testBit x &&
    ((N x).filter (fun y => y==v || mask.testBit y)).length ≤ 1

/-- Two distinct nonroot vertices of residual degree at most one cannot
both be internal or terminal in the same spanning continuation. -/
private theorem leaf_last (N : Nbr) {v mask x : Nat} {S hint : List Nat}
    (nd : (v::S).Nodup) (chain : EdgeChain (edge N) (v::S))
    (bits : ∀j, mask.testBit j=true ↔ j∈S) (inL : x∈leaves N v mask hint) :
    (v::S).getLast?=some x := by
  obtain ⟨_,h⟩ := List.mem_filter.mp inL
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have xs := (bits x).mp h.1
  by_contra no
  have hd : (v::S).head?≠some x := by
    intro hv
    exact (List.nodup_cons.mp nd).1 ((Option.some.inj hv).symm ▸ xs)
  obtain ⟨a,b,ab,xa,xb⟩ := interior_two nd (.tail _ xs) hd no
  have sym (i j : Nat) (w : edge N i j=true) : edge N j i=true := by
    simpa only [edge,decide_eq_true_eq,and_comm] using w
  have mem {w : Nat} (uw : Uses (v::S) x w) :
      w∈(N x).filter (fun y => y==v || mask.testBit y) := by
    have ok := uses_legal sym chain uw
    simp only [edge,decide_eq_true_eq] at ok
    refine List.mem_filter.mpr ⟨ok.1,?_⟩
    rcases List.mem_cons.mp (uses_mem_right uw) with eqv|ins
    · simp [eqv]
    · simp [(bits w).mpr ins]
  have ma := mem xa
  have mb := mem xb
  generalize (N x).filter (fun y => y==v || mask.testBit y)=l at ma mb h
  cases l with
  | nil => simp at ma
  | cons t l =>
    cases l with
    | nil => exact ab ((List.mem_singleton.mp ma).trans (List.mem_singleton.mp mb).symm)
    | cons b l => simp at h

/-- Search continuations from v. The mask represents the unused vertices.
Only neighbours of the previous tip can lose degree at a step. Hints merely
save degree tests; every rejection rechecks the low-degree witnesses. -/
def enumerate (N : Nbr) : Nat → Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0,v,_,pre,_ => [(v::pre).reverse]
  | n+1,v,mask,pre,hint =>
    let low := leaves N v mask hint
    if low.any (fun x => some x != low.head?) then [] else
      ((N v).filter mask.testBit).flatMap fun x =>
        enumerate N n x (mask ^^^ 2^x) (v::pre) (low.take 1 ++ N v)

theorem enumerate_complete (N : Nbr) (v mask : Nat) (pre hint S : List Nat)
    (nd : (v::S).Nodup) (chain : EdgeChain (edge N) (v::S))
    (bits : ∀j, mask.testBit j=true ↔ j∈S) :
    (v::pre).reverse ++ S ∈ enumerate N S.length v mask pre hint := by
  induction S generalizing mask v pre hint with
  | nil => simp [enumerate]
  | cons x S ih =>
    let low := leaves N v mask hint
    have clear : low.any (fun a => some a != low.head?)=false := by
      cases hd : low.head? with
      | none =>
        have emp : low=[] := List.head?_eq_none_iff.mp hd
        simp [emp]
      | some b =>
        have hb : b∈low := List.mem_of_mem_head? (by simp [hd])
        apply List.any_eq_false.mpr
        intro a ha
        have eqv := Option.some.inj ((leaf_last N nd chain bits ha).symm.trans
          (leaf_last N nd chain bits hb))
        simp [hd,eqv]
    have up : x∈N v := (of_decide_eq_true (List.chain'_cons.mp chain).1).1
    have present := (bits x).mpr (.head _)
    have next : ∀j,(mask ^^^ 2^x).testBit j=true ↔ j∈S := by
      intro j
      rw [Nat.testBit_xor,Nat.testBit_two_pow]
      by_cases hj : x=j
      · subst j
        simp [present,(List.nodup_cons.mp (List.nodup_cons.mp nd).2).1]
      · simp [hj,bits,Ne.symm hj]
    simp only [List.length_cons,enumerate,show leaves N v mask hint=low from rfl,clear,Bool.false_eq_true,if_false]
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_filter.mpr ⟨up,present⟩,?_⟩
    simpa [List.append_assoc] using ih x _ (v::pre) (low.take 1++N v)
      (List.nodup_cons.mp nd).2 (List.chain'_cons.mp chain).2 next

def bitMask : List Nat → Nat
  | [] => 0
  | a::s => 2^a ||| bitMask s

theorem bitMask_spec (s : List Nat) (j : Nat) : (bitMask s).testBit j=true ↔ j∈s := by
  induction s with
  | nil => simp [bitMask]
  | cons a s ih => rw [bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]; tauto

end CubicTrap.PentagonFactor.NatPathCheck
#print axioms CubicTrap.PentagonFactor.NatPathCheck.enumerate_complete
