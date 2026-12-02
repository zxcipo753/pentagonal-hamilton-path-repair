import PortDomainPropagate
import Mathlib.Data.List.MinMax

namespace CubicTrap.HaarPentagon.DenseEleven

/-- Parallel bit counts merely order the branches. -/
private def population (w : Nat) : Nat :=
  let a:=w-((w>>>1) &&& 1431655765)
  let b:=(a &&& 858993459)+((a>>>2) &&& 858993459)
  let c:=(b+(b>>>4)) &&& 252645135
  ((c*16843009)>>>24) &&& 255

private def wordIndex (w : Nat) := population (w-1)

private def singletonWord (w : Nat) : Bool := w==1 <<< wordIndex w

private def pivot (D : Array Nat) : Option (Fin 22) :=
  ((List.finRange 22).filter (fun b=>!singletonWord (D.getD b.val 0))).argmin
    (fun b=>population (D.getD b.val 0))

private def decoded (D:Array Nat) : Array Nat :=
  Array.ofFn (fun b : Fin 22=>wordIndex (D.getD b.val 0))

private theorem decode_of_fixed {D : Array Nat} {A : PortAssignment} (ad : Admits D A)
    (done:pivot D=none) : decoded D=Array.ofFn (fun b : Fin 22 => (A b).val) := by
  apply congrArg Array.ofFn
  funext b
  have fin : (fun i : Fin 22=>wordIndex (D.getD i.val 0)) b=(A b).val := by
    have none:=List.argmin_eq_none.mp done
    have single : singletonWord (D.getD b.val 0)=true := by
      by_contra no
      have mem : b∈(List.finRange 22).filter (fun x=>!singletonWord (D.getD x.val 0)) :=
        by
          apply List.mem_filter.mpr
          refine ⟨List.mem_finRange _,?_⟩
          cases h : singletonWord (D.getD b.val 0)
          · rfl
          · exact (no h).elim
      rw [none] at mem
      exact List.not_mem_nil mem
    let w:=D.getD b.val 0
    have shape : w=1 <<< wordIndex w := beq_iff_eq.mp single
    have hit:w.testBit (A b).val=true:=ad b
    conv at hit => lhs; arg 1; rw [shape]
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hit
    exact hit
  exact fin

/-- The budget counts quotient blocks on which a split can occur.
Failure at the cutoff preserves soundness even for excessive input domains. -/
private def branchAll (r : Nat) (leaf:Array Nat→Bool) :
    Nat → Array Nat → List (Fin 22) → Bool
  | fuel,D,todo =>
    match propagateDomains r D todo with
    | none => true
    | some T =>
      match pivot T with
      | none => leaf (decoded T)
      | some b =>
        match fuel with
        | 0 => false
        | n+1 => (List.finRange 32).all fun v =>
          !(T.getD b.val 0).testBit v.val ||
            branchAll r leaf n (T.setIfInBounds b.val (1 <<< v.val)) [b]

/-- Checks a decidable condition on every system of matching words surviving
geometric propagation. The leaf array contains decoded five-bit words. -/
def allAssignments (r : Nat) (initial : Array Nat) (leaf:Array Nat→Bool) : Bool :=
  branchAll r leaf 22 initial (List.finRange 22)

theorem allAssignments_sound {r : Nat} {A : PortAssignment} {initial:Array Nat} {leaf:Array Nat→Bool}
    (hr:r∈[3,4,5,9]) (size:initial.size=22) (ad:Admits initial A) (co:Consistent r A)
    (check:allAssignments r initial leaf=true) : leaf (Array.ofFn (fun b : Fin 22=>(A b).val))=true := by
  have go (fuel:Nat) (D:Array Nat) (todo:List (Fin 22)) (sz:D.size=22) (a:Admits D A)
      (ok:branchAll r leaf fuel D todo=true) : leaf (Array.ofFn (fun b : Fin 22=>(A b).val))=true := by
    induction fuel generalizing D todo with
    | zero =>
      obtain ⟨V,h,_,real⟩:=propagateDomains_valid hr co D todo sz a
      cases ep:pivot V with
      | none => simpa [branchAll,h,ep,decode_of_fixed real ep] using ok
      | some b => simp [branchAll,h,ep] at ok
    | succ n ih =>
      obtain ⟨V,h,sv,real⟩:=propagateDomains_valid hr co D todo sz a
      cases ep:pivot V with
      | none => simpa [branchAll,h,ep,decode_of_fixed real ep] using ok
      | some b =>
        rw [branchAll] at ok
        simp only [h,ep] at ok
        let v:=A b
        have accepted:=List.all_eq_true.mp ok v (List.mem_finRange _)
        have sub:branchAll r leaf n (V.setIfInBounds b.val (1 <<< v.val)) [b]=true := by
          simpa only [v,real b,Bool.not_true,Bool.false_or] using accepted
        apply ih _ [b] (by simpa using sv) (admits_set sv real b ?_) sub
        simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
        rfl
  exact go 22 initial (List.finRange 22) size ad check

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.allAssignments_sound
