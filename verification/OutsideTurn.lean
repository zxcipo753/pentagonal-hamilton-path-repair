import GapTurn

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating
open private impossible_end from PentSaturation

/-- The incidences at a vertex off a pivot and its two tips are unchanged.
For simple path orderings on a common support, so is its endpoint status. -/
theorem outside_turn {α : Type} {P Q : List α} {x z y v : α}
    (perm : Q.Perm P) (nd : P.Nodup)
    (bal : edges P+{s(x,z)}=edges Q+{s(x,y)}) (vx : v≠x) (vz : v≠z) (vy : v≠y) :
    (∀w, Uses P v w ↔ Uses Q v w) ∧ (IsEnd P v ↔ IsEnd Q v) := by
  have dis {a w : α} (va : v≠a) : s(v,w)≠s(x,a) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨bad,_⟩|⟨bad,_⟩
    · exact vx bad
    · exact va bad
  have pass {R S : List α} {a b w : α}
      (eqv : edges R+{s(x,a)}=edges S+{s(x,b)}) (vb : v≠b) (old : Uses R v w) :
      Uses S v w := by
    have h : s(v,w)∈edges R+{s(x,a)} := Multiset.mem_add.mpr (.inl old)
    rw [eqv] at h
    exact (Multiset.mem_add.mp h).resolve_right (fun m => dis vb (Multiset.mem_singleton.mp m))
  have transfer (w : α) : Uses P v w ↔ Uses Q v w := ⟨pass bal vy,pass bal.symm vz⟩
  have ends {R S : List α} (same : S.Perm R) (nr : R.Nodup)
      (both : ∀w, Uses R v w ↔ Uses S v w) (tip : IsEnd R v) : IsEnd S v := by
    by_contra nt
    have here : v∈R := by
      rcases tip with hd|tl
      · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hd
        exact .head _
      · exact List.mem_of_getLast? tl
    obtain ⟨a,b,ab,ea,eb⟩ := interior_two (same.nodup_iff.mpr nr) (same.mem_iff.mpr here)
      (fun hd => nt (.inl hd)) (fun tl => nt (.inr tl))
    exact impossible_end nr ab ((both a).mpr ea) ((both b).mpr eb) tip
  exact ⟨transfer,ends perm nd transfer,ends perm.symm (perm.nodup_iff.mpr nd) (fun w => (transfer w).symm)⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.outside_turn
