import ThreeColourCycle
import Mathlib.Data.Finset.Union

namespace CubicTrap.HaarPentagon
variable {p : ℕ} [NeZero p]

private def blocked (a b c : ZMod p) (d : Block p) : Finset (ZMod p) :=
  if d.1 then {d.2-a, d.2-(a-b+c), d.2-c}
  else {d.2, d.2-(a-b), d.2-(c-b)}

omit [NeZero p] in
private theorem blocked_card (a b c : ZMod p) (d : Block p) :
    (blocked a b c d).card ≤ 3 := by
  unfold blocked
  split <;> exact le_trans (Finset.card_insert_le ..)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le ..) (by simp)))

/-- A set of s prescribed blocks can meet at most 3s translates of the
hexagon in a fixed three-colour direction. -/
theorem avoiding_hexagon (r : ZMod p) (ord : orderOf r=5) (D : Finset (Block p))
    (small : 3*D.card<p) {i j k : Fin 5} (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    ∃ A B C E F G : Block p, [A,B,C,E,F,G].Nodup ∧
      (∀ z∈[A,B,C,E,F,G], z∉D) ∧
      cross r A i=B ∧ cross r B j=C ∧ cross r C k=E ∧
      cross r E i=F ∧ cross r F j=G ∧ cross r G k=A := by
  let a:=port r i
  let b:=port r j
  let c:=port r k
  let S:=D.biUnion (blocked a b c)
  have bound : S.card ≤ 3*D.card := calc
    _ ≤ ∑ d ∈ D, (blocked a b c d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, 3 := Finset.sum_le_sum (fun d _ => blocked_card _ _ _ d)
    _ = _ := by simp [Nat.mul_comm]
  have miss : ∃s : ZMod p,s∉S := by
    by_contra! all
    have full : S=Finset.univ := Finset.eq_univ_of_forall all
    rw [full,Finset.card_univ,ZMod.card] at bound
    omega
  obtain ⟨s,hs⟩ := miss
  have safe (d : Block p) (m : s∈blocked a b c d) : d∉D :=
    fun hd => hs (Finset.mem_biUnion.mpr ⟨d,hd,m⟩)
  have ab : a≠b := fun eqv => ij (port_inj r ord eqv)
  have bc : b≠c := fun eqv => jk (port_inj r ord eqv)
  have ac : a≠c := fun eqv => ik (port_inj r ord eqv)
  refine ⟨(false,s),(true,s+a),(false,s+(a-b)),(true,s+(a-b+c)),
    (false,s+(c-b)),(true,s+c),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have west : a≠a-b+c := by intro h; apply bc; linear_combination h
    have east : a-b+c≠c := by intro h; apply ab; linear_combination h
    simp [ab,bc,Ne.symm bc,ac,west,east,sub_ne_zero.mpr ab,sub_ne_zero.mpr bc.symm]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> apply safe <;> simp [blocked]
  all_goals simp [cross,a,b,c,port] <;> ring

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.avoiding_hexagon
