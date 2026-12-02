import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

namespace CubicTrap.PackedTurns

/-- Raw little-endian bytes. The length is stored separately. -/
def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+256*pack xs

def pair (P : List Nat) : Nat × Nat := (pack P,pack P.reverse)

theorem pack_append (A B : List Nat) :
    pack (A++B)=pack A+256^A.length*pack B := by
  induction A with
  | nil => simp [pack]
  | cons a A ih =>
    simp only [List.cons_append,pack,List.length_cons,pow_succ,ih]
    ring

theorem pack_bound {A : List Nat} (small : ∀x∈A,x<256) : pack A<256^A.length := by
  induction A with
  | nil => decide
  | cons x A ih =>
    have t:=ih (fun u h=>small _ (.tail _ h))
    have h:=small _ (.head _)
    simp only [pack,List.length_cons,pow_succ]
    omega

theorem split_pack (A B : List Nat) (small : ∀x∈A,x<256) :
    pack (A++B)%(256^A.length)=pack A ∧ pack (A++B)/(256^A.length)=pack B := by
  have b:=pack_bound small
  have pos : 0<256^A.length := pow_pos (by decide) _
  rw [pack_append]
  constructor
  · simpa using Nat.mod_eq_of_lt b
  · rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt b,Nat.zero_add]

theorem head_byte {x : Nat} {T : List Nat} (small : x<256) : pack (x::T)%256=x := by
  simp [pack,Nat.mod_eq_of_lt small]

def byte (w j : Nat) := (w/256^j)%256

theorem byte_read (A : List Nat) (x : Nat) (B : List Nat) (small : ∀v∈A,v<256) (hx : x<256) :
    byte (pack (A++x::B)) A.length=x := by rw [byte,(split_pack A (x::B) small).2,head_byte hx]

/-- Keep the first k forward bytes and reverse the remaining n-k bytes.
The second output is the reverse of the new forward word. -/
def suffixFlip (n k : Nat) (s : Nat × Nat) : Nat × Nat :=
  let a:=256^k
  let b:=256^(n-k)
  (s.1%a + a*(s.2%b), s.1/a + b*(s.2/b))

theorem suffixFlip_exact (A B : List Nat) (sa : ∀x∈A,x<256) (sb : ∀x∈B,x<256) :
    suffixFlip (A++B).length A.length (pair (A++B))=pair (A++B.reverse) := by
  have pa:=split_pack A B sa
  have pb:=split_pack B.reverse A.reverse (fun x h=>sb x (List.mem_reverse.mp h))
  simp only [List.length_reverse] at pb
  simp only [suffixFlip,pair,List.length_append,Nat.add_sub_cancel_left,List.reverse_append,
    List.reverse_reverse,pa.1,pa.2,pb.1,pb.2,List.length_reverse]
  simp only [pack_append,List.length_reverse]

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.suffixFlip_exact
