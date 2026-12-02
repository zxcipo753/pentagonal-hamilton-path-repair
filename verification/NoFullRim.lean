import HaarStatic
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private closed_path_support from HaarStatic
variable {p : ℕ}

/-- The five rim edges of one block cannot all lie on a simple near-spanning path. -/
theorem no_full_rim [Fact p.Prime] (_r : ZMod p) {P : List (Vertex p)} {h : Vertex p}
    (nd : P.Nodup) (sup : ∀ v, v∈P ↔ v≠h) (B : Block p) (i : Fin 5) :
    ∃ t : Fin 5, ¬Uses P (B,i+t) (B,i+(t+1)) := by
  by_contra! full
  have ring (j : Fin 5) : Uses P (B,j) (B,j+1) := by
    simpa only [← add_assoc,add_sub_cancel] using full (j-i)
  have separate (j : Fin 5) : (B,j+1)≠(B,j-1) := fun eqv =>
    (show ∀ c : Fin 5,c+1≠c-1 by decide) j (congrArg Prod.snd eqv)
  have stays {v w : Vertex p} (edge : Uses P v w) (inside : v.1=B) : w.1=B := by
    obtain ⟨T,j⟩ := v
    change T=B at inside
    subst T
    have prev : Uses P (B,j) (B,j-1) := uses_symm (by simpa using ring (j-1))
    rcases neighbors_of_two nd (separate j) (ring j) prev edge with rfl|rfl <;> rfl
  have loyal {u v : Vertex p} (edge : Uses P u v) : u.1=B ↔ v.1=B :=
    ⟨stays edge,stays (uses_symm edge)⟩
  let w : Vertex p := ((!B.1,B.2),h.2+1)
  have miss : w≠h := fun eqv =>
    (show ∀ j : Fin 5,j+1≠j by decide) _ (congrArg Prod.snd eqv)
  have elsewhere : w.1≠B := by
    intro eqv
    have eqs := congrArg Prod.fst eqv
    cases hb : B.1 <;> simp [w,hb] at eqs
  have inB := uses_mem (ring 0)
  cases P with
  | nil => simp at inB
  | cons a L =>
    by_cases h₁ : a.1=B
    · have out := closed_path_support (fun v : Vertex p => v.1≠B)
        (fun edge => (loyal edge).not) rfl (not_not_intro h₁) w ((sup w).mpr miss)
      exact out elsewhere
    · exact (closed_path_support (fun v : Vertex p => v.1=B) (fun edge => loyal edge)
        rfl h₁ (B,0) inB) rfl

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.no_full_rim
