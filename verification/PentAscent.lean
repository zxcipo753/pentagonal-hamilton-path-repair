import PentSaturation

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

private theorem flip_steps {n} {p q : List α} (r : Rotations e n p q) :
    Rotations e n p.reverse q.reverse := by
  induction r with
  | start => exact .start
  | right _ step ih => exact .left ih (by simpa using step)
  | left _ step ih => simpa using Rotations.right ih step

theorem StableTwo.reverse {p : List α} (h : StableTwo g p) : StableTwo g p.reverse := by
  constructor
  · intro n q small reach z x endz adj
    have rev : Rotations e n p q.reverse := by simpa using flip_steps reach
    have endr : IsEnd q.reverse z := by
      rcases endz with first|last
      · exact .inr (by simpa using first)
      · exact .inl (by simpa using last)
    simpa using h.covered small rev endr adj
  · intro n q small reach
    have rev : Rotations e n p q.reverse := by simpa using flip_steps reach
    simpa only [matchCount_reverse] using h.ceiling small rev

/-- A matching-count local maximum reachable at a cost of at most two
rotations per matching edge gained from the initial path. -/
theorem efficient_peak (g : Frame α ι e) (p : List α) :
    ∃ q n, n + 2 * matchCount g.mate p ≤ 2 * matchCount g.mate q ∧ Rotations e n p q ∧
      ∀ {j r}, j ≤ 2 → Rotations e j q r → matchCount g.mate r ≤ matchCount g.mate q := by
  classical
  let ok (r : List α) := ∃ l, l + 2*matchCount g.mate p ≤ 2*matchCount g.mate r ∧ Rotations e l p r
  let all := p.permutations.toFinset.filter ok
  have mem (r : List α) : r∈all ↔ ok r := by
    simp only [all,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun h => ⟨reach_perm h.choose_spec.2.reach,h⟩⟩
  obtain ⟨q,m,best⟩ := all.exists_max_image (matchCount g.mate) ⟨p,(mem p).mpr ⟨0,by omega,.start⟩⟩
  obtain ⟨n,eff,reach⟩ := (mem q).mp m
  refine ⟨q,n,eff,reach,?_⟩
  intro j r small move
  by_contra! larger
  have rmem := (mem r).mpr ⟨n+j,by omega,reach.trans move⟩
  exact (Nat.not_le_of_lt larger) (best r rmem)

/-- Every port in both endpoint pentagons is used; the two blocks differ. -/
def FullEndpointBlocks (g : Frame α ι e) (q : List α) : Prop :=
  ∃ a z, q.head?=some a ∧ q.getLast?=some z ∧ g.block a ≠ g.block z ∧
    ∀ y, g.block y=g.block a ∨ g.block y=g.block z → Uses q y (g.mate y)

/-- A bounded alternative for any prescribed path, independent of graph
order. Closing its two ends permits an exchange of at most one edge. -/
theorem efficient_saturation_or_exit (g : Frame α ι e) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true)) (size : 2≤p.length) :
    (∃ n q z x, n ≤ (p.length - 2*matchCount g.mate p) + 1 ∧ Rotations e n p q ∧
      IsEnd q z ∧ x∉p ∧ e z x=true) ∨
    (∃ n q a z, n ≤ p.length - 2*matchCount g.mate p ∧ Rotations e n p q ∧
      q.head?=some a ∧ q.getLast?=some z ∧ e z a=true) ∨
    (∃ n q, n ≤ p.length - 2*matchCount g.mate p ∧ Rotations e n p q ∧ FullEndpointBlocks g q) := by
  classical
  obtain ⟨q,n,eff,reach,top⟩ := efficient_peak g p
  have perm := reach_perm reach.reach
  have ndq := perm.nodup_iff.mpr nd
  have lq := reach_path g.symm legal reach.reach
  have len := perm.length_eq
  have two : 2 ≤ q.length := by omega
  have nonempty : q≠[] := by rintro rfl; simp at two
  have score := matchCount_double_le g.mate g.invol q ndq
  have cost : n ≤ p.length - 2*matchCount g.mate p := by omega
  by_cases grow : ∃ r j z x, j≤1 ∧ Rotations e j q r ∧ IsEnd r z ∧ x∉r ∧ e z x=true
  · obtain ⟨r,j,z,x,b,st,ez,miss,edge⟩ := grow
    exact .inl ⟨n+j,r,z,x,by omega,reach.trans st,ez,
      fun h => miss ((reach_perm (reach.trans st).reach).mem_iff.mpr h),edge⟩
  right
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr nonempty)
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr nonempty)
  by_cases linked : e z a=true
  · exact .inl ⟨n,q,a,z,cost,reach,ha,hz,linked⟩
  right
  have apart : e z a=false := Bool.eq_false_iff.mpr linked
  have back : e a z=false := Bool.eq_false_iff.mpr (fun ax => linked (g.symm _ _ ax))
  have st : StableTwo g q := by
    constructor
    · intro j r small mov t x ez adj
      by_contra absent
      exact grow ⟨r,j,t,x,small,mov,ez,absent,adj⟩
    · exact top
  have sep := CubicTrap.PentagonFactor.ends_separate ndq two ha hz
  have right := local_full_right g ndq lq st ha hz sep apart
  have left := local_full_right g (List.nodup_reverse.mpr ndq)
    (List.chain'_reverse.mpr (lq.imp (fun _ _ edge => g.symm _ _ edge))) st.reverse
    (by simpa using hz) (by simpa using ha) sep.symm back
  refine ⟨n,q,cost,reach,a,z,ha,hz,right.1,fun y hy => hy.elim (fun b => ?_) (right.2 y)⟩
  simpa only [Uses,reverse_edges] using left.2 y b

/-- Rotation-only form: an extension within twice the number of vertices
minus twice the initial matching count, or two saturated endpoint blocks. -/
theorem bounded_saturation_or_growth (g : Frame α ι e) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true)) (size : 2≤p.length)
    {c h : α} (onPath : c∈p) (out : h∉p) (edge : e c h=true) :
    (∃ n q z x, n < 2*p.length - 2*matchCount g.mate p ∧ Rotations e n p q ∧
      IsEnd q z ∧ x∉p ∧ e z x=true) ∨
    (∃ n q, n ≤ p.length - 2*matchCount g.mate p ∧ Rotations e n p q ∧ FullEndpointBlocks g q) := by
  rcases efficient_saturation_or_exit g nd legal size with ⟨n,q,z,x,cost,r,ez,miss,adj⟩ |
      ⟨n,q,a,z,cost,r,ha,hz,za⟩ | dense
  · have mass := matchCount_double_le g.mate g.invol p nd
    exact .inl ⟨n,q,z,x,by omega,r,ez,miss,adj⟩
  · have perm := reach_perm r.reach
    obtain ⟨t,j,small,run,ex⟩ := closed_expose_bounded (reach_path g.symm legal r.reach) ha hz za
      (perm.mem_iff.mpr onPath)
    have mass := matchCount_double_le g.mate g.invol p nd
    have len := perm.length_eq
    exact .inl ⟨n+j,t,c,h,by omega,r.trans run,ex,out,edge⟩
  · exact .inr dense

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.efficient_saturation_or_exit
#print axioms CubicTrap.PentagonFactor.bounded_saturation_or_growth
