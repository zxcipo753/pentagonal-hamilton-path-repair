import NoFullRim
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private force_away use_at_hole from HaarStatic
variable {p : ℕ}

/-- The matching edges of the prescribed path have colours in a cyclic interval
of length three. -/
def ConsecutiveUsed (r : ZMod p) (P : List (Vertex p)) (i : Fin 5) :=
  ∀v, Uses P v (mate r v) → v.2=i ∨ v.2=i+1 ∨ v.2=i+2

/-- If neither rim neighbour of the hole is an endpoint, their nonconsecutive
matching colours have to be the two outside colours of the interval. -/
theorem consecutive_hole_middle (r : ZMod p) (h : Vertex p) {P : List (Vertex p)} {i : Fin 5}
    (nd : P.Nodup) (leg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (pal : ConsecutiveUsed r P i) (noUp : ¬IsEnd P (up h)) (noDown : ¬IsEnd P (down h)) :
    h.2=i+1 := by
  have absent : h∉P := fun mem => (sup h).mp mem rfl
  have nu : up h≠h := fun eqv => (show ∀ a : Fin 5,a+1≠a by decide) _ (congrArg Prod.snd eqv)
  have ndn : down h≠h := fun eqv => (show ∀ a : Fin 5,a-1≠a by decide) _ (congrArg Prod.snd eqv)
  have one := pal _ (use_at_hole nd leg ((sup _).mpr nu) noUp absent (.inr (by simp [down,up])))
  have two := pal _ (use_at_hole nd leg ((sup _).mpr ndn) noDown absent (.inl (by simp [down,up])))
  exact (show ∀ a i : Fin 5, (a+1=i ∨ a+1=i+1 ∨ a+1=i+2) →
    (a-1=i ∨ a-1=i+1 ∨ a-1=i+2) → a=i+1 by decide) h.2 i one two

/-- In a complete endpoint-free block, an omitted rim edge forces the
matching edges at both of its ends. For a three-colour interval one of these
two matching edges has the middle colour. Only this block's palette matters. -/
theorem ordinary_middle_used [Fact p.Prime] (r : ZMod p) (h : Vertex p) {P : List (Vertex p)}
    (nd : P.Nodup) (leg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    (B : Block p) (i : Fin 5) (nh : B≠h.1) (inside : ∀ t : Fin 5, ¬IsEnd P (B,t))
    (localPal : ∀ v : Vertex p, v.1=B → Uses P v (mate r v) → v.2=i ∨ v.2=i+1 ∨ v.2=i+2) :
    Uses P (B,i+1) (mate r (B,i+1)) := by
  obtain ⟨t,gap⟩ := no_full_rim r nd sup B 0
  simp only [zero_add] at gap
  have present (j : Fin 5) : (B,j)∈P := (sup _).mpr (fun eqv => nh (congrArg Prod.fst eqv))
  have left : Uses P (B,t) (mate r (B,t)) := by
    by_contra no
    exact gap (force_away nd leg (present t) (inside t) no).1
  have right : Uses P (B,t+1) (mate r (B,t+1)) := by
    by_contra no
    have prev := (force_away nd leg (present (t+1)) (inside _) no).2
    exact gap (uses_symm (by simpa [down] using prev))
  have a := localPal _ rfl left
  have b := localPal _ rfl right
  have one := (show ∀ t i : Fin 5, (t=i ∨ t=i+1 ∨ t=i+2) →
    (t+1=i ∨ t+1=i+1 ∨ t+1=i+2) → t=i+1 ∨ t+1=i+1 by decide) t i a b
  exact one.elim (fun eqv => eqv ▸ left) (fun eqv => eqv ▸ right)

/-- When the hole is the middle colour, restricting just the mate block to
the interval forces at least one endpoint into that block. -/
theorem mateblock_end_of_local [Fact p.Prime] (r : ZMod p) (h : Vertex p) {P : List (Vertex p)}
    (nd : P.Nodup) (leg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h)
    {i : Fin 5} (hc : h.2=i+1)
    (localPal : ∀v : Vertex p,v.1=(mate r h).1 → Uses P v (mate r v) →
      v.2=i ∨ v.2=i+1 ∨ v.2=i+2) :
    ∃ z : Vertex p, IsEnd P z ∧ z.1=(mate r h).1 := by
  classical
  let B := (mate r h).1
  by_contra no
  have neither (t : Fin 5) : ¬IsEnd P (B,t) := fun tip => no ⟨(B,t),tip,rfl⟩
  have used := ordinary_middle_used r h nd leg sup B i (cross_ne r h.1 h.2) neither localPal
  have centre : (B,i+1)=mate r h := Prod.ext rfl hc.symm
  rw [centre,show mate r (mate r h)=h from (frame r).invol h] at used
  exact (sup h).mp (uses_mem_right used) rfl

theorem consecutive_hole_and_end [Fact p.Prime] (r : ZMod p) (h : Vertex p)
    {P : List (Vertex p)} {i : Fin 5} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (pal : ConsecutiveUsed r P i)
    (noUp : ¬IsEnd P (up h)) (noDown : ¬IsEnd P (down h)) :
    h.2=i+1 ∧ ∃z : Vertex p, IsEnd P z ∧ z.1=(mate r h).1 := by
  have mid := consecutive_hole_middle r h nd leg sup pal noUp noDown
  exact ⟨mid,mateblock_end_of_local r h nd leg sup mid (fun v _ => pal v)⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.consecutive_hole_and_end
#print axioms CubicTrap.HaarPentagon.mateblock_end_of_local
