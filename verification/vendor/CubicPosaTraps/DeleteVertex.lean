import Hamilton
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange

namespace CubicTrap

private theorem cyclic_chain {α : Type*} {n : ℕ} {E : α → α → Prop}
    (g : Fin (n+1) → α) (h : ∀ i, E (g i) (g (i+1))) : (List.ofFn g).Chain' E := by
  apply List.chain'_ofFn.mpr
  intro i hi
  let k : Fin n := ⟨i,by omega⟩
  simpa only [Fin.coeSucc_eq_succ] using h k.castSucc

/-- Cutting a Hamilton cyclic ordering at a prescribed vertex gives a path
    which can be completed by reattaching that vertex at either endpoint. -/
theorem cutHamiltonCycle {α : Type*} {N : ℕ} [NeZero N] {E : α → α → Prop}
    (f : Fin N ≃ α) (cyclic : ∀ i, E (f i) (f (i+1))) (v : α) :
    ∃ q : List α, (v :: q).Nodup ∧ (v :: q).Chain' E ∧ (q ++ [v]).Chain' E ∧
      (∀ x, x ∈ v :: q) ∧ q.length+1=N := by
  classical
  cases N with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    let j := f.symm v
    let g (i : Fin (n+1)) := f (j+i)
    let q := List.ofFn fun i : Fin n => g i.succ
    have ht : List.ofFn g = v :: q := by simp [List.ofFn_succ, q, g, j]
    have hgc (i : Fin (n+1)) : E (g i) (g (i+1)) := by simpa [g,add_assoc] using cyclic (j+i)
    have hr : List.ofFn (fun i => g (i+1)) = q ++ [v] := by
      rw [List.ofFn_succ']
      simp [List.concat_eq_append,Fin.coeSucc_eq_succ,q,g,j]
    refine ⟨q,ht ▸ List.nodup_ofFn.mpr (f.injective.comp (add_right_injective j)),
      ht ▸ cyclic_chain g hgc, hr ▸ cyclic_chain (fun i => g (i+1)) (fun i => hgc (i+1)),
      ?_,by simp [q]⟩
    intro x
    rw [← ht, List.mem_ofFn]
    exact ⟨f.symm x - j, by simp [g, add_comm j]⟩

/-- An arbitrary simple ordering missing only `v` has a permutation to which
    `v` can be appended at either end to form a spanning path. -/
theorem oneMissingSameSupport {α : Type*} {N : ℕ} [NeZero N] {E : α → α → Prop}
    (f : Fin N ≃ α) (cyclic : ∀ i, E (f i) (f (i+1))) {p : List α} (hp : p.Nodup)
    (v : α) (hs : ∀ x, x ∈ p ↔ x ≠ v) :
    ∃ q : List α, q.Perm p ∧ (v :: q).Nodup ∧ (v :: q).Chain' E ∧ (q ++ [v]).Chain' E ∧
      (∀ x, x ∈ v :: q) ∧ (1 < N → q ≠ []) := by
  obtain ⟨q,hn,hc,hr,ha,hl⟩ := cutHamiltonCycle f cyclic v
  have hq := List.nodup_cons.mp hn
  refine ⟨q,(List.perm_ext_iff_of_nodup hq.2 hp).mpr ?_,hn,hc,hr,ha,?_⟩
  · intro x
    rw [hs]
    constructor
    · rintro h rfl
      exact hq.1 h
    · intro h
      exact (List.mem_cons.mp (ha x)).resolve_left h
  · rintro h rfl
    simp at hl
    omega

end CubicTrap
