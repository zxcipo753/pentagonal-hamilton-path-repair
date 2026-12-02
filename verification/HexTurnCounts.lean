import HaarCircuitGeometry
namespace CubicTrap.HaarPentagon.ColourNorm
open private no_small value_triple from HaarTripleSums

/-- Positions whose consecutive quotient colours have cyclic distance two.
The index denotes the first of the two edges meeting at that turn. -/
def farTurns (c : Fin 6 → Fin 5) : Finset (Fin 6) :=
  Finset.univ.filter fun t => c t+2=c (t+1) ∨ c (t+1)+2=c t

private def bit (a b : Fin 5) := decide (a+2=b ∨ b+2=a)
private def sixBits (a b c d e f : Fin 5) :=
  [bit a b,bit b c,bit c d,bit d e,bit e f,bit f a].count true

private theorem card_bits (c : Fin 6 → Fin 5) :
    (farTurns c).card=sixBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have combine : ∀a b c d e f : Bool,
      (Finset.univ.filter (fun j : Fin 6 => (![a,b,c,d,e,f] j : Bool)=true)).card=
      [a,b,c,d,e,f].count true := by decide
  rw [sixBits,←combine]
  congr 1
  ext t
  fin_cases t <;> simp [farTurns,bit]

private def signedNorm (a b c d e f : Fin 5) := norm (diff (triple a c e) (triple b d f))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
private theorem low_table : ∀ a b c d e f : Fin 5, a≠b → b≠c → c≠d → d≠e → e≠f → f≠a →
    (sixBits a b c d e f=0 →
      signedNorm a b c d e f=5 ∨ signedNorm a b c d e f=155 ∨ signedNorm a b c d e f=405) ∧
    (sixBits a b c d e f=1 → signedNorm a b c d e f=5 ∨ signedNorm a b c d e f=55) := by
  decide +kernel

private theorem cast_norm {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (a b c d e f : Fin 5) (eqv : port r a+port r c+port r e=port r b+port r d+port r f) :
    ((signedNorm a b c d e f : Int) : ZMod p)=0 := by
  let x:=triple a c e
  let y:=triple b d f
  have eqn : x.value r=y.value r := by simpa only [x,y,value_triple] using eqv
  apply norm_vanish r ord
  dsimp only [diff,Counts.value]
  push_cast
  dsimp only [Counts.value] at eqn
  linear_combination eqn

private theorem not_factor {p : Nat} [Fact p.Prime] (n : Nat) (prime : n.Prime)
    (different : p≠n) : (n : ZMod p)≠0 := by
  intro z
  exact different ((Nat.prime_dvd_prime_iff_eq Fact.out prime).mp
    ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp z))

/-- The small-turn primes for actual simple hexagons; individual colour
multiplicities may be unbalanced. -/
theorem hexagon_turn_counts {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) :
    ((farTurns c).card=0 → p=31) ∧ ((farTurns c).card=1 → p=11) := by
  have diff (t : Fin 6) : t≠t+2 := by revert t; decide
  have nb (t : Fin 6) : c t≠c (t+1) := by
    intro eqv
    have next := step (t+1)
    rw [←step t,←eqv,cross_invol] at next
    exact diff t (by simpa [add_assoc] using distinct next)
  have table:=low_table (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (nb 0) (nb 1) (nb 2) (nb 3) (nb 4) (nb 5)
  have z:=cast_norm r ord _ _ _ _ _ _ (hexagon_voltage r b c step)
  have small:=no_small r ord
  have nz3 : (3 : ZMod p)≠0 := not_factor 3 (by decide) small.2.1
  have nz5 : (5 : ZMod p)≠0 := not_factor 5 (by decide) small.2.2
  rw [card_bits]
  constructor
  · intro zero
    by_contra exc
    have nz31 : (31 : ZMod p)≠0 := not_factor 31 (by decide) exc
    rcases table.1 zero with a|a|a
    · exact nz5 (by simpa only [a,Int.cast_ofNat] using z)
    · apply mul_ne_zero nz5 nz31
      convert z using 1
      rw [a]
      norm_num
    · apply mul_ne_zero (pow_ne_zero 4 nz3) nz5
      convert z using 1
      rw [a]
      norm_num
  · intro one
    by_contra exc
    have nz11 : (11 : ZMod p)≠0 := not_factor 11 (by decide) exc
    rcases table.2 one with a|a
    · exact nz5 (by simpa only [a,Int.cast_ofNat] using z)
    · apply mul_ne_zero nz5 nz11
      convert z using 1
      rw [a]
      norm_num
/-- The support bound counts actual complete pentagons, indexed by the
incoming edge on a simple hexagon. -/
theorem narrow_hexagon_full_counts {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (b : Fin 6 → Block p) (distinct : Function.Injective b) (c : Fin 6 → Fin 5)
    (step : ∀t, cross r (b t) (c t)=b (t+1)) (f : Vertex p) (P : List (Vertex p))
    (narrow : ∀t, PentagonFactor.NarrowPort (frame r) f P (b t,c t))
    (base : b 0∈PentagonFactor.shieldBlocks (frame r) f P)
    (nd : P.Nodup) (leg : P.Chain' (fun u v => adj r u v=true)) (long : 2≤P.length)
    (safe : ¬Alternating.Uses P f (mate r f)) (no : ¬PentagonFactor.UsableGrowth (frame r) f P) :
    let full:=Finset.univ.filter (fun t : Fin 6 => ∀j : Fin 5, (b (t+1),j)∈P)
    (p≠31 → 1≤full.card) ∧ (p≠31 → p≠11 → 2≤full.card) := by
  let full:=Finset.univ.filter (fun t : Fin 6 => ∀j : Fin 5, (b (t+1),j)∈P)
  have sub : farTurns c⊆full := by
    intro t mem
    have near := (Finset.mem_filter.mp mem).2
    have ports : ∀x y : Fin 5, x+2=y ∨ y+2=x → x≠y ∧ y≠x+1 ∧ x≠y+1 := by decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hexagon_far_turn_full r b distinct c step
      f P narrow base nd leg long safe no t (ports _ _ near)⟩
  have bound := Finset.card_le_card sub
  obtain ⟨zero,one⟩ := hexagon_turn_counts r ord b distinct c step
  change (p≠31 → 1≤full.card) ∧ (p≠31 → p≠11 → 2≤full.card)
  constructor
  · intro hx
    have hz : (farTurns c).card≠0 := fun h => hx (zero h)
    omega
  · intro hx hy
    have hz : (farTurns c).card≠0 := fun h => hx (zero h)
    have ho : (farTurns c).card≠1 := fun h => hy (one h)
    omega

/-- Explicit closed six-cycles attain the two low turn counts. -/
theorem sharp_turn_counts :
    (let r : ZMod 11:=3
     let b : Fin 6 → Block 11:=![(false,0),(true,1),(false,9),(true,10),(false,7),(true,5)]
     let c : Fin 6 → Fin 5:=![0,1,0,1,2,3]
     orderOf r=5 ∧ Function.Injective b ∧ (∀t, cross r (b t) (c t)=b (t+1)) ∧ (farTurns c).card=1) ∧
    (let r : ZMod 31:=2
     let b : Fin 6 → Block 31:=![(false,0),(true,1),(false,30),(true,0),(false,29),(true,2)]
     let c : Fin 6 → Fin 5:=![0,1,0,1,2,1]
     orderOf r=5 ∧ Function.Injective b ∧ (∀t, cross r (b t) (c t)=b (t+1)) ∧ (farTurns c).card=0) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor <;> refine ⟨orderOf_eq_prime (by decide) (by decide),?_,by decide,by decide⟩
  all_goals intro i j; revert i j; decide

end CubicTrap.HaarPentagon.ColourNorm
#print axioms CubicTrap.HaarPentagon.ColourNorm.hexagon_turn_counts
#print axioms CubicTrap.HaarPentagon.ColourNorm.narrow_hexagon_full_counts
#print axioms CubicTrap.HaarPentagon.ColourNorm.sharp_turn_counts
