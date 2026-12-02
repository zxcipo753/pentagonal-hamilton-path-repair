import HaarSparsePacking
import HexTurnCounts

namespace CubicTrap.HaarPentagon
open ColourNorm
open private CubicTrap.HaarPentagon.ColourNorm.cast_norm
  CubicTrap.HaarPentagon.ColourNorm.signedNorm CubicTrap.HaarPentagon.ColourNorm.not_factor from HexTurnCounts
open private CubicTrap.HaarPentagon.ColourNorm.no_small from HaarTripleSums

private def Far (i j : Fin 5) := i ≠ j ∧ i ≠ j+1 ∧ j ≠ i+1
private instance (i j : Fin 5) : Decidable (Far i j) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem far_symm {i j : Fin 5} (h : Far i j) : Far j i := ⟨h.1.symm,h.2.2,h.2.1⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem far_norm_table : ∀ a b c d e f : Fin 5, Far a b → Far c d → Far e f →
    let v := CubicTrap.HaarPentagon.ColourNorm.signedNorm a b c d e f
    v=5 ∨ v=55 ∨ v=155 ∨ v=405 := by decide +kernel

/-- An edge between two destinations of nonconsecutive matching ports
has coordinate difference equal to a directed difference of far colours. -/
private theorem pair_offset {p : ℕ} (r : ZMod p) {v x y : Block p} (ne : x ≠ y)
    (h : FarDestinations r v {x,y}) :
    ∃ i j : Fin 5, Far i j ∧ y.2-x.2=port r i-port r j := by
  classical
  obtain ⟨i,j,ij,ijf,jif,eqv⟩ := h
  have far : Far i j := ⟨ij,ijf,jif⟩
  have xx : x=cross r v i ∨ x=cross r v j := by
    have m : x∈({x,y} : Finset (Block p)) := by simp
    simpa only [eqv,Finset.mem_insert,Finset.mem_singleton] using m
  have yy : y=cross r v i ∨ y=cross r v j := by
    have m : y∈({x,y} : Finset (Block p)) := by simp
    simpa only [eqv,Finset.mem_insert,Finset.mem_singleton] using m
  rcases v with ⟨s,v⟩
  rcases xx with X|X <;> rcases yy with Y|Y
  · exact (ne (X.trans Y.symm)).elim
  · subst x; subst y
    cases s
    · exact ⟨j,i,far_symm far,by simp [cross]⟩
    · exact ⟨i,j,far,by simp [cross]⟩
  · subst x; subst y
    cases s
    · exact ⟨i,j,far,by simp [cross]⟩
    · exact ⟨j,i,far_symm far,by simp [cross]⟩
  · exact (ne (X.trans Y.symm)).elim

/-- Three different destinations joined pairwise across far ports force
characteristic 11 or 31. No assumptions are made on the path or the cycle rank. -/
theorem far_destination_triangle {p : ℕ} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    {x y z u v w : Block p} (xy : x≠y) (yz : y≠z) (zx : z≠x)
    (a : FarDestinations r u {x,y}) (b : FarDestinations r v {y,z}) (c : FarDestinations r w {z,x}) :
    p=11 ∨ p=31 := by
  obtain ⟨i,j,fij,dij⟩ := pair_offset r xy a
  obtain ⟨k,l,fkl,dkl⟩ := pair_offset r yz b
  obtain ⟨m,n,fmn,dmn⟩ := pair_offset r zx c
  have eqv : port r i+port r k+port r m=port r j+port r l+port r n := by
    linear_combination -dij-dkl-dmn
  have vanish := CubicTrap.HaarPentagon.ColourNorm.cast_norm r ord i j k l m n eqv
  have small := CubicTrap.HaarPentagon.ColourNorm.no_small r ord
  have n3 : (3 : ZMod p)≠0 := CubicTrap.HaarPentagon.ColourNorm.not_factor 3 (by decide) small.2.1
  have n5 : (5 : ZMod p)≠0 := CubicTrap.HaarPentagon.ColourNorm.not_factor 5 (by decide) small.2.2
  by_contra! outside
  have n11 : (11 : ZMod p)≠0 := CubicTrap.HaarPentagon.ColourNorm.not_factor 11 (by decide) outside.1
  have n31 : (31 : ZMod p)≠0 := CubicTrap.HaarPentagon.ColourNorm.not_factor 31 (by decide) outside.2
  rcases far_norm_table i j k l m n fij fkl fmn with t|t|t|t
  · exact n5 (by simpa only [t,Int.cast_ofNat] using vanish)
  · apply mul_ne_zero n5 n11
    rw [t] at vanish
    convert vanish using 1
    norm_num
  · apply mul_ne_zero n5 n31
    rw [t] at vanish
    convert vanish using 1
    norm_num
  · apply mul_ne_zero n5 (pow_ne_zero 4 n3)
    rw [t] at vanish
    convert vanish using 1
    norm_num

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.far_destination_triangle
