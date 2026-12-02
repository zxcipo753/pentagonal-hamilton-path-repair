import PackedPhysicalGoals
namespace CubicTrap.PackedTurns

/-- A raw byte at position j without a wide division. -/
def byteHot (w j : Nat) := (w >>> (8*j)) &&& 255

private theorem pow256 (n : Nat) : 2^(8*n)=256^n := by rw [pow_mul]; rfl

theorem byteHot_eq (w j : Nat) : byteHot w j=byte w j := by
  change ((w >>> (8*j)) &&& (2^8-1))=_
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow256]
  rfl

/-- Shift-and-mask implementation of the two packed successor words. -/
def flipHot (n k : Nat) (s : Nat×Nat) : Nat×Nat :=
  let a:=8*k
  let b:=8*(n-k)
  let lowA:=s.1 &&& ((1 <<< a)-1)
  let lowB:=s.2 &&& ((1 <<< b)-1)
  (lowA+(lowB <<< a), (s.1 >>> a)+((s.2 >>> b) <<< b))

theorem flipHot_eq (n k : Nat) (s : Nat×Nat) : flipHot n k s=suffixFlip n k s := by
  have lowN (x k : Nat) : x &&& ((1 <<< (8*k))-1)=x%256^k := by
    rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,pow256]
  unfold flipHot
  dsimp only
  rw [lowN,lowN]
  simp only [suffixFlip,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,pow256]
  simp [Nat.mul_comm]

def pivotHot (edge : Nat→Nat→Bool) (n j : Nat) (s : Nat×Nat) : Option (Nat×Nat) :=
  if j<n ∧ edge (s.2 &&& 255) (byteHot s.1 j)=true then some (flipHot n (j+1) s) else none

private theorem low (x : Nat) : x &&& 255=x%256 := Nat.and_two_pow_sub_one_eq_mod x 8

theorem pivotHot_eq (edge : Nat→Nat→Bool) (n j : Nat) (s : Nat×Nat) :
    pivotHot edge n j s=pivotUsing edge n j s := by
  simp [pivotHot,pivotUsing,flipHot_eq,byteHot_eq,low]

def turnHot (edge : Nat→Nat→Bool) (n : Nat) (left : Bool) (j : Nat) (s : Nat×Nat) : Option (Nat×Nat) :=
  if left then (pivotHot edge n j s.swap).map Prod.swap else pivotHot edge n j s

theorem turnHot_eq (edge : Nat→Nat→Bool) (n : Nat) (left : Bool) (j : Nat) (s : Nat×Nat) :
    turnHot edge n left j s=turnUsing edge n left j s := by simp [turnHot,turnUsing,pivotHot_eq]

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.turnHot_eq
