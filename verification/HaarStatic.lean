import HaarHost
import PentSaturation
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.Alternating.peel_uses from LadderDegree
variable {p : ℕ}

/-- A palette for the matching edges of one ordering, with no orbit
or quantifier over subsequent rotations. -/
def TwoUsed (r : ZMod p) (P : List (Vertex p)) (i j : Fin 5) :=
  ∀ v, Uses P v (mate r v) → v.2=i ∨ v.2=j

private theorem force_away {r : ZMod p} {P : List (Vertex p)} {v : Vertex p}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => adj r x y=true)) (inside : v∈P)
    (nonend : ¬IsEnd P v) (forbidden : ¬Uses P v (mate r v)) :
    Uses P v (up v) ∧ Uses P v (down v) := by
  apply CubicTrap.PentagonFactor.forced_two nd inside nonend
  intro c use
  exact ((moves r v c).mp (uses_legal (frame r).symm leg use)).resolve_left (fun eqv => forbidden (eqv ▸ use))

private theorem use_at_hole {r : ZMod p} {P : List (Vertex p)} {h v : Vertex p}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => adj r x y=true)) (inside : v∈P)
    (nonend : ¬IsEnd P v) (missing : h∉P) (near : up v=h ∨ down v=h) :
    Uses P v (mate r v) := by
  by_contra no
  have rims := force_away nd leg inside nonend no
  rcases near with eqv|eqv
  · exact missing (eqv ▸ uses_mem_right rims.1)
  · exact missing (eqv ▸ uses_mem_right rims.2)

private theorem closed_path_support {α : Type} {P : List α} (S : α→Prop)
    (closed : ∀ {u v}, Uses P u v → (S u ↔ S v)) {x} (head : P.head?=some x) (hx : ¬S x) :
    ∀ y∈P, ¬S y := by
  induction P generalizing x with
  | nil => simp
  | cons a L ih =>
    obtain rfl := Option.some.inj head
    cases L with
    | nil => simpa using hx
    | cons b t =>
      have ab : Uses (a::b::t) a b := (CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inl ⟨rfl,rfl⟩))
      have bh : ¬S b := fun sb => hx ((closed ab).mpr sb)
      have tail := ih (fun h => closed ((CubicTrap.Alternating.peel_uses ..).mpr (.inr h))) rfl bh
      intro y mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact hx
      · exact tail y rest

private theorem special_block [Fact p.Prime] (h a z : Block p) : ∃ b : Block p, b≠h ∧ b≠a ∧ b≠z := by
  classical
  have lo : 4≤Fintype.card (Block p) := by
    simp only [Block,Fintype.card_prod,Fintype.card_bool,ZMod.card]
    have := (Fact.out (p:=p.Prime)).two_le
    omega
  by_contra! all
  have eqv : (Finset.univ : Finset (Block p))⊆{h,a,z} := by
    intro b _
    by_cases h₁ : b=h
    · simp [h₁]
    by_cases h₂ : b=a
    · simp [h₂]
    simp [all b h₁ h₂]
  have lb := Finset.card_le_card eqv
  have ub : ({h,a,z} : Finset (Block p)).card≤3 :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
  simp only [Finset.card_univ] at lb
  omega

/-- A near-spanning ordering which actually uses at most two matching
colours already exposes a rim neighbour of the missing vertex. -/
theorem two_used_exposes [Fact p.Prime] {r : ZMod p} {P : List (Vertex p)} {h u z : Vertex p}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => adj r x y=true))
    (span : ∀ v, v∈P ↔ v≠h) (head : P.head?=some u) (last : P.getLast?=some z)
    {i j : Fin 5} (palette : TwoUsed r P i j) :
    IsEnd P (up h) ∨ IsEnd P (down h) := by
  by_contra! ends
  have absent : h∉P := fun mem => (span h).mp mem rfl
  have nu : up h≠h := fun eqv => (show ∀ a : Fin 5, a+1≠a by decide) _ (congrArg Prod.snd eqv)
  have ndn : down h≠h := fun eqv => (show ∀ a : Fin 5, a-1≠a by decide) _ (congrArg Prod.snd eqv)
  have one := palette _ (use_at_hole nd leg ((span _).mpr nu) ends.1 absent
    (.inr (by simp [down,up])))
  have two := palette _ (use_at_hole nd leg ((span _).mpr ndn) ends.2 absent
    (.inl (by simp [down,up])))
  have sep : (up h).2 ≠ (down h).2 := (show ∀ a : Fin 5, a+1≠a-1 by decide) h.2
  have ports {v} (used : Uses P v (mate r v)) : v.2=(up h).2 ∨ v.2=(down h).2 := by
    have three := palette v used
    rcases one with a|a <;> rcases two with b|b <;> rcases three with c|c <;>
      first | exact (sep (a.trans b.symm)).elim | exact .inl (c.trans a.symm) | exact .inr (c.trans b.symm)
  obtain ⟨B,bh,ba,bz⟩ := special_block h.1 u.1 z.1
  have present (t : Fin 5) : (B,t)∈P := (span _).mpr (fun eqv => bh (congrArg Prod.fst eqv))
  have notTip (t : Fin 5) : ¬IsEnd P (B,t) := by
    rintro (top|bottom)
    · exact ba (congrArg Prod.fst (Option.some.inj (top.symm.trans head)))
    · exact bz (congrArg Prod.fst (Option.some.inj (bottom.symm.trans last)))
  let F (t : Fin 5) := t=(up h).2 ∨ t=(down h).2
  have both (t : Fin 5) (no : ¬F t) : Uses P (B,t) (B,t+1) ∧ Uses P (B,t) (B,t-1) :=
    force_away nd leg (present t) (notTip t) (fun used => no (ports used))
  have disjoint (t) (sel : F t) : ¬F (t+1) ∧ ¬F (t-1) :=
    (show ∀ t a : Fin 5, (t=a+1 ∨ t=a-1) → (¬(t+1=a+1 ∨ t+1=a-1) ∧ ¬(t-1=a+1 ∨ t-1=a-1)) by decide) t h.2 sel
  have all (t : Fin 5) : Uses P (B,t) (B,t+1) ∧ Uses P (B,t) (B,t-1) := by
    by_cases sel : F t
    · obtain ⟨upn,dnn⟩ := disjoint t sel
      exact ⟨uses_symm (by simpa using (both (t+1) upn).2),
        uses_symm (by simpa using (both (t-1) dnn).1)⟩
    · exact both t sel
  have stays {v w : Vertex p} (used : Uses P v w) (here : v.1=B) : w.1=B := by
    obtain ⟨b,t⟩ := v; change b=B at here; subst b
    have distinct : (B,t+1)≠(B,t-1) := fun eqv =>
      (show ∀ a : Fin 5, a+1≠a-1 by decide) _ (congrArg Prod.snd eqv)
    rcases neighbors_of_two nd distinct (all t).1 (all t).2 used with rfl|rfl <;> rfl
  have outside := closed_path_support (fun v : Vertex p => v.1=B)
    (fun use => ⟨stays use,stays (uses_symm use)⟩) head (Ne.symm ba)
  exact outside (B,0) (present 0) rfl
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.two_used_exposes
