import SwitchArrival
namespace CubicTrap.PentagonFactor
variable {ι : Type}

private theorem component_mono {H : SimpleGraph ι} {A B : Set ι} (sub : A⊆B) {j : ι}
    (old : inCyclicComponent H A j) : inCyclicComponent H B j := by
  obtain ⟨mem,i,reach,w,cy⟩ := old
  let emb := H.induceHomOfLE sub
  exact ⟨sub mem,emb i,reach.map emb.toHom,w.map emb.toHom,cy.map emb.injective⟩

theorem survives_step_down (H : SimpleGraph ι) (K : Set ι) (T : ι → ι → Prop) (n : ℕ) :
    ∀i j,survivesPhases H K T (n+1) i j → survivesPhases H K T n i j := by
  induction n with
  | zero => exact fun _ _ h => h.1
  | succ n ih =>
    intro i j h
    exact ⟨h.1,component_mono (H:=H) (A:={z | (z=i ∨ z∈K) ∧ survivesPhases H K T (n+1) z i}) (B:={z | (z=i ∨ z∈K) ∧ survivesPhases H K T n z i}) (fun z hz => ⟨hz.1,ih z i hz.2⟩) h.2⟩

private theorem next_congr (H : SimpleGraph ι) (K : Set ι) (T : ι → ι → Prop)
    {n m : ℕ} (same : survivesPhases H K T n=survivesPhases H K T m) :
    survivesPhases H K T (n+1)=survivesPhases H K T (m+1) := by
  funext i j
  simp only [survivesPhases,same]

/-- The quotient test stabilizes by the square of the number of blocks,
regardless of the number of changes of moving end. -/
theorem survives_fixed_point [Fintype ι] (H : SimpleGraph ι) (K : Set ι) (T : ι → ι → Prop) :
    ∃ n≤Fintype.card ι ^ 2, ∀k, survivesPhases H K T (n+k)=survivesPhases H K T n := by
  classical
  let S (n : ℕ) : Finset (ι×ι) := Finset.univ.filter (fun b => survivesPhases H K T n b.1 b.2)
  have member (n : ℕ) (i j : ι) : (i,j) ∈ S n ↔ survivesPhases H K T n i j := by simp [S]
  have sub (n : ℕ) : S (n+1)⊆S n := by
    rintro ⟨i,j⟩ m
    exact (member ..).mpr (survives_step_down H K T n i j ((member ..).mp m))
  let N:=Fintype.card ι ^ 2
  have bound : (S 0).card ≤ N := by simpa [N,pow_two] using (S 0).card_le_univ
  have stop : ∃ n≤N, S n=S (n+1) := by
    by_contra! none
    have dec {k : ℕ} (hk : k≤N+1) : (S k).card+k ≤ (S 0).card := by
      induction k with
      | zero => simp
      | succ k ih =>
        have prev := ih (by omega)
        have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub k,Ne.symm (none k (by omega))⟩)
        omega
    have last := dec (k:=N+1) le_rfl
    omega
  obtain ⟨n,le,stop⟩ := stop
  have fixed : survivesPhases H K T (n+1)=survivesPhases H K T n := by
    funext i j
    exact propext ((member (n+1) i j).symm.trans (stop ▸ member n i j))
  refine ⟨n,le,?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact (next_congr H K T ih).trans fixed

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.survives_fixed_point
