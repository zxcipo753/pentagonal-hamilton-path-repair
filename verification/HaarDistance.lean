import HaarFamily
import ColourWalk

namespace CubicTrap.HaarPentagon
open PentagonFactor
variable {p : ℕ}

private def offset (r : ZMod p) (s : Bool) (i : Fin 5) :=
  if s then -port r i else port r i

private theorem cross_coord (r : ZMod p) (s : Bool) (x : ZMod p) (i : Fin 5) :
    (frame r).colourStep (s,x) i=(!s,x+offset r s i) := by
  change cross r (s,x) i=_
  cases s <;> simp [cross,offset,sub_eq_add_neg]

private theorem offset_not (r : ZMod p) (s : Bool) (i : Fin 5) :
    offset r (!s) i= -offset r s i := by cases s <;> simp [offset]

private theorem pairs (r : ZMod p) (i j : Fin 5) (s : Bool) (x : ZMod p) (n : ℕ) :
    ColourWalk (frame r) i j (s,x) (2*n) (s,x+(n : ZMod p)*(offset r s i-offset r s j)) := by
  induction n with
  | zero => simpa using (ColourWalk.nil : ColourWalk (frame r) i j (s,x) 0 (s,x))
  | succ n ih =>
    have t := ih.left.right
    rw [cross_coord,cross_coord,offset_not,Bool.not_not] at t
    rw [show 2*(n+1)=2*n+1+1 by omega]
    convert t using 1
    simp only [Prod.mk.injEq,true_and,Prod.snd,Nat.cast_succ]
    ring

private theorem swap {g : PentagonFactor.Frame α ι e} {i j : Fin 5} {u v : ι} {n : ℕ}
    (w : ColourWalk g i j u n v) : ColourWalk g j i u n v := by
  induction w with
  | nil => exact .nil
  | left _ ih => exact ih.right
  | right _ ih => exact ih.left

/-- In the quotient, the union of any two selected matchings gives routes of
length at most p between any two blocks. Opposite directions around the
alternating cycle are needed for the half-length bound. -/
theorem two_port_distance [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) {i j : Fin 5}
    (ne : i≠j) (start goal : Block p) :
    ∃ n≤p, ColourWalk (frame r) i j start n goal := by
  rcases start with ⟨s,x⟩
  rcases goal with ⟨t,y⟩
  let a := offset r s i
  let b := offset r s j
  let d := a-b
  have dn : d≠0 := by
    apply sub_ne_zero.mpr
    have distinct := (port_inj r ord).ne ne
    cases s <;> simpa [a,b,offset] using distinct
  have pos : 0<p := Fact.out (p:=p.Prime) |>.pos
  have plus (n : ℕ) : ColourWalk (frame r) i j (s,x) (2*n) (s,x+(n:ZMod p)*d) := pairs ..
  have minus (n : ℕ) : ColourWalk (frame r) i j (s,x) (2*n) (s,x-(n:ZMod p)*d) := by
    convert swap (pairs r j i s x n) using 1
    dsimp [d,a,b]; congr 1; ring
  by_cases eqs : t=s
  · subst t
    let k := ((y-x)/d).val
    have small : k<p := ZMod.val_lt _
    have hit : x+(k:ZMod p)*d=y := by simp [k,dn]
    by_cases short : 2*k≤p
    · exact ⟨2*k,short,hit ▸ plus k⟩
    · have neg : ((p-k:ℕ):ZMod p)=-(k:ZMod p) := by
        rw [Nat.cast_sub small.le]; simp
      have w := minus (p-k)
      rw [neg,neg_mul,sub_neg_eq_add,hit] at w
      exact ⟨_,by omega,w⟩
  · have st : t= !s := by cases s <;> cases t <;> simp_all
    subst t
    let k := ((y-x-a)/d).val
    have small : k<p := ZMod.val_lt _
    have hit : x+(k:ZMod p)*d+a=y := by simp [k,dn]; ring
    by_cases short : 2*k+1≤p
    · have w := (plus k).left
      rw [cross_coord] at w
      exact ⟨_,short,hit ▸ w⟩
    · have neg : ((p-(k+1):ℕ):ZMod p)=-((k:ZMod p)+1) := by
        rw [Nat.cast_sub (by omega)]; simp
      have w := (minus (p-(k+1))).right
      rw [cross_coord,neg] at w
      have he : x- -((k:ZMod p)+1)*d+b=y := by
        rw [←hit]; dsimp [d]; ring
      exact ⟨_,by omega,he ▸ w⟩
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.two_port_distance
