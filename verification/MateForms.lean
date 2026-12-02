import MaskPath
import GenericFarTurn

namespace CubicTrap.PentagonFactor.MateForms
open Posa PosaExchange Alternating SharpRepair PentEscape
open HaarPentagon.Isolated
open private CubicTrap.HaarPentagon.Isolated.encode CubicTrap.HaarPentagon.Isolated.triple_degree from MaskPath
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

/-- Ports 1 and 4 have no used external edge. The external edge at 3 is
retained. Only the two remaining incidences need be specified. -/
def external (a b : Bool) (t : Fin 5) : Bool :=
  if t=0 then a else if t=2 then b else decide (t=3)

private def localDegree (R : Fin 32) (a b : Bool) (t : Fin 5) : ℕ :=
  (rim R (t-1)).toNat + (rim R t).toNat + (external a b t).toNat

/-- Low bit t of R specifies the rim edge from t to t+1. -/
def Pattern (g : Frame α ι e) (B : Rim e g.mate) (P : List α)
    (R : Fin 32) (a b : Bool) : Prop :=
  (∀t, Uses P (B.f t) (B.f (t+1)) ↔ rim R t=true) ∧
  (∀t, Uses P (B.f t) (g.mate (B.f t)) ↔ external a b t=true)

private theorem extract (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (all : ∀t,B.f t∈P) (off₁ : ¬Uses P (B.f 1) (g.mate (B.f 1)))
    (off₄ : ¬Uses P (B.f 4) (g.mate (B.f 4))) (on₃ : Uses P (B.f 3) (g.mate (B.f 3))) :
    ∃ R a b, Pattern g B P R a b ∧
      ∀t, localDegree R a b t=if IsEnd P (B.f t) then 1 else 2 := by
  classical
  let bit (t : Fin 5) := decide (Uses P (B.f t) (B.f (t+1)))
  let extBit (t : Fin 5) := decide (Uses P (B.f t) (g.mate (B.f t)))
  obtain ⟨R,rr⟩ := CubicTrap.HaarPentagon.Isolated.encode bit
  have ext (t : Fin 5) : external (extBit 0) (extBit 2) t=extBit t := by
    fin_cases t <;> simp [external,extBit,off₁,off₄,on₃]
  have len : 2≤P.length := by
    have distinct : B.f 0≠B.f 1 := fun eqv => (by decide : (0:Fin 5)≠1) (B.f.injective eqv)
    cases P with
    | nil => exact False.elim (List.not_mem_nil (all 0))
    | cons x xs => cases xs with
      | nil =>
        have a₀ := all 0; have a₁ := all 1
        simp only [List.mem_singleton] at a₀ a₁
        exact (distinct (a₀.trans a₁.symm)).elim
      | cons y ys => simp
  refine ⟨R,extBit 0,extBit 2,⟨fun t => by simp [rr,bit],fun t => by simp [ext,extBit]⟩,?_⟩
  intro t
  let x := B.f t
  have prev : bit (t-1)=decide (Uses P x (B.f (t-1))) := by
    unfold bit
    rw [sub_add_cancel]
    change decide (Uses P (B.f (t-1)) x)=decide (Uses P x (B.f (t-1)))
    by_cases used : Uses P x (B.f (t-1))
    · simp [used,uses_symm used]
    · simp [used,show ¬Uses P (B.f (t-1)) x from fun z => used (uses_symm z)]
  unfold localDegree
  rw [rr,rr,ext,prev]
  have sides : B.f (t-1)≠B.f (t+1) := fun eqv =>
    (show ∀t:Fin 5,t-1≠t+1 by decide) _ (B.f.injective eqv)
  have deg := CubicTrap.HaarPentagon.Isolated.triple_degree (v:=x) nd sup len sides
    (B.external t (t-1)).symm (B.external t (t+1)).symm
    (fun _ edge => (B.adj t _).mp (uses_legal g.symm leg edge))
  simpa only [x,bit,extBit,if_neg ((sup _).mp (all t))] using deg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem no_end_table : ∀ (R : Fin 32) (a b : Bool),
    (∀t,localDegree R a b t=2) → R=27 ∧ a=false ∧ b=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem one_end_table : ∀ (R : Fin 32) (a b : Bool) (z : Fin 5),
    (∀t,localDegree R a b t=if t=z then 1 else 2) →
    (z=4 ∧ R=11 ∧ a=true ∧ b=true) ∨ (z=1 ∧ R=26 ∧ a=true ∧ b=true) ∨
    (z=4 ∧ R=23 ∧ a=false ∧ b=false) ∨ (z=2 ∧ R=27 ∧ a=false ∧ b=false) := by decide

/-- An ordinary mate block has the unique through arc 2–1–0–4–3. -/
theorem no_end_shape (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (all : ∀t,B.f t∈P) (off₁ : ¬Uses P (B.f 1) (g.mate (B.f 1)))
    (off₄ : ¬Uses P (B.f 4) (g.mate (B.f 4))) (on₃ : Uses P (B.f 3) (g.mate (B.f 3)))
    (none : ∀t, ¬IsEnd P (B.f t)) : Pattern g B P 27 false true := by
  obtain ⟨R,a,b,pattern,deg⟩ := extract g B nd leg sup all off₁ off₄ on₃
  obtain ⟨rfl,rfl,rfl⟩ := no_end_table R a b (fun t => by simpa [none t] using deg t)
  exact pattern

/-- With a unique end in the block, these are the four complete edge patterns.
In particular, exposing 1 with the far edge retained forces all three
remaining external edges. -/
theorem one_end_shapes (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (all : ∀t,B.f t∈P) (off₁ : ¬Uses P (B.f 1) (g.mate (B.f 1)))
    (off₄ : ¬Uses P (B.f 4) (g.mate (B.f 4))) (on₃ : Uses P (B.f 3) (g.mate (B.f 3)))
    (z : Fin 5) (tip : ∀t, IsEnd P (B.f t) ↔ t=z) :
    (z=4 ∧ Pattern g B P 11 true true) ∨ (z=1 ∧ Pattern g B P 26 true true) ∨
    (z=4 ∧ Pattern g B P 23 false false) ∨ (z=2 ∧ Pattern g B P 27 false false) := by
  obtain ⟨R,a,b,pattern,deg⟩ := extract g B nd leg sup all off₁ off₄ on₃
  rcases one_end_table R a b z (fun t => by simpa only [tip t] using deg t) with
      ⟨tz,rfl,rfl,rfl⟩|⟨tz,rfl,rfl,rfl⟩|⟨tz,rfl,rfl,rfl⟩|⟨tz,rfl,rfl,rfl⟩
  · exact .inl ⟨tz,pattern⟩
  · exact .inr (.inl ⟨tz,pattern⟩)
  · exact .inr (.inr (.inl ⟨tz,pattern⟩))
  · exact .inr (.inr (.inr ⟨tz,pattern⟩))

end CubicTrap.PentagonFactor.MateForms
#print axioms CubicTrap.PentagonFactor.MateForms.no_end_shape
#print axioms CubicTrap.PentagonFactor.MateForms.one_end_shapes
