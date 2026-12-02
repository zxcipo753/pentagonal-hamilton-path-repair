import PrimeTricyclicRepair
import Std.Sat.CNF

namespace CubicTrap.ElevenRup
open Std.Sat

/-- A table of literal masks, addressed from the low-order end of the index. -/
inductive Table where
  | leaf (n : Nat)
  | fork (even odd : Table)

def Table.get : Table → Nat → Nat
  | .leaf n, _ => n
  | .fork e o, i => if i%2=0 then e.get (i/2) else o.get (i/2)

def mask (c : CNF.Clause Nat) : Nat :=
  c.foldr (fun l m => 2^(2*l.1+l.2.toNat) ||| m) 0

def Holds (v : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ v (i/2) = decide (i%2=1)

private theorem unionH {v : Nat → Bool} {a b : Nat} :
    Holds v (a ||| b) ↔ Holds v a ∨ Holds v b := by
  simp only [Holds,Nat.testBit_or,Bool.or_eq_true]
  aesop

private theorem oneH {v : Nat → Bool} {p : Nat} :
    Holds v (2^p) ↔ v (p/2)=decide (p%2=1) := by
  simp [Holds,Nat.testBit_two_pow]

private theorem maskH {v : Nat → Bool} {c : CNF.Clause Nat} :
    c.eval v = true → Holds v (mask c) := by
  induction c with
  | nil => simp [CNF.Clause.eval]
  | cons l c ih =>
    rcases l with ⟨j,b⟩
    intro h
    change (v j == b || CNF.Clause.eval v c) = true at h
    change Holds v (2^(2*j+b.toNat) ||| mask c)
    rcases Bool.or_eq_true_iff.mp h with same|rest
    · apply unionH.mpr ∘ Or.inl
      apply oneH.mpr
      cases b <;> simp_all [Bool.toNat]
      simpa [show (2*j+1)/2=j by omega] using same
    · exact unionH.mpr (.inr (ih rest))

private theorem subH {a b : Nat} {v : Nat → Bool} (h : a ||| b = b) (sat : Holds v a) :
    Holds v b := h ▸ (unionH.mpr (.inl sat))

private def opposite (p : Nat) := if p%2=0 then p+1 else p-1

private theorem exclusive {v : Nat → Bool} {p : Nat} (hp : Holds v (2^p)) :
    ¬Holds v (2^(opposite p)) := by
  rw [oneH] at hp ⊢
  unfold opposite
  split <;> rename_i h
  · have d : (p+1)/2=p/2 := by omega
    have k : (p+1)%2=1 := by omega
    simp [d,k]
    simpa [h] using hp
  · have d : (p-1)/2=p/2 := by omega
    have k : (p-1)%2=0 := by omega
    have l : p%2=1 := by omega
    simp [d,k]; simpa [l] using hp

/-- Each 24-bit instruction refers to a preceding clause. A nonzero low
field names its forced literal plus one. Zero marks a conflicting clause. -/
def checkRow (D : Table) (bound : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, absent, code =>
    let j := code % 16777216 / 1024
    let t := code % 1024
    decide (j<bound) &&
      (if t=0 then decide (D.get j ||| absent=absent)
       else let p:=t-1
            let a:=absent ||| 2^p
            decide (D.get j ||| a=a) &&
              checkRow D bound n (absent ||| 2^(opposite p)) (code/16777216))

private theorem rowSound {v : Nat→Bool} {D : Table} {b : Nat}
    (prev : ∀j<b,Holds v (D.get j)) (n a c : Nat) :
    checkRow D b n a c=true → ¬Holds v a → False := by
  induction n generalizing a c with
  | zero => simp [checkRow]
  | succ n ih =>
    intro good no
    obtain ⟨lt,good⟩ := Bool.and_eq_true_iff.mp good
    have witness := prev _ (of_decide_eq_true lt)
    split at good
    · exact no (subH (of_decide_eq_true good) witness)
    · obtain ⟨step,next⟩ := Bool.and_eq_true_iff.mp good
      have unit := (unionH.mp (subH (of_decide_eq_true step) witness)).resolve_left no
      exact ih _ _ next (fun use => (unionH.mp use).elim no (exclusive unit))

def checkInputs (D : Table) : Nat → CNF Nat → Bool
  | _, [] => true
  | i, c::cs => decide (mask c=D.get i) && checkInputs D (i+1) cs

private theorem inputSound {v : Nat→Bool} (D : Table) (cs : CNF Nat) (i : Nat)
    (sat : cs.eval v=true) (check : checkInputs D i cs=true) :
    ∀k<cs.length, Holds v (D.get (i+k)) := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp sat
    obtain ⟨eqv,ok⟩ := Bool.and_eq_true_iff.mp check
    intro k hk
    cases k with
    | zero => simpa [←of_decide_eq_true eqv] using maskH first
    | succ k => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) rest ok k (by simpa using hk)

def checkBatch (D H : Table) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => let c:=H.get i
              checkRow D i 512 (D.get i) c && checkBatch D H (i+1) n

theorem batchSound {v : Nat→Bool} (D H : Table) (i n : Nat)
    (prev : ∀ k < i,Holds v (D.get k)) (ok : checkBatch D H i n=true) :
    ∀ k < i+n,Holds v (D.get k) := by
  induction n generalizing i with
  | zero => simpa using prev
  | succ n ih =>
    obtain ⟨row,rest⟩ := Bool.and_eq_true_iff.mp ok
    have atI : Holds v (D.get i) := by
      by_contra bad
      exact rowSound prev _ _ _ row bad
    have extended (k : Nat) (hk : k < i+1) : Holds v (D.get k) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|e
      · exact prev _ l
      · exact e ▸ atI
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) extended rest

theorem initial {v : Nat→Bool} {cs : CNF Nat} {D : Table}
    (sat : cs.eval v=true) (ok : checkInputs D 0 cs=true) : ∀k<cs.length,Holds v (D.get k) := by
  simpa using inputSound D cs 0 sat ok

theorem absurdEmpty {v : Nat→Bool} : ¬Holds v 0 := by simp [Holds]

end CubicTrap.ElevenRup
