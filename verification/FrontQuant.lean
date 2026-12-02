import FrontCloseBound
import FrontSquareModel
import FrontPivot
import FrontGain
import Mathlib.Data.List.Permutation

namespace CubicTrap.Alternating
open Posa PosaExchange SharpRepair
variable {α : Type} {e : α → α → Bool}

private def Efficient (e : α → α → Bool) (m : α → α) (p r : List α) :=
  ∃ n, n ≤ 2 * matchCount m r ∧ Rotations e n p r

private theorem max_efficient (m : α → α) (p : List α) :
    ∃ q, Efficient e m p q ∧ ∀ r, Efficient e m p r → matchCount m r ≤ matchCount m q := by
  classical
  let all := p.permutations.toFinset.filter (Efficient e m p)
  have mem (q : List α) : q ∈ all ↔ Efficient e m p q := by
    simp only [all,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,r⟩ := h
    exact reach_perm r.reach
  obtain ⟨q,hq,best⟩ := all.exists_max_image (matchCount m) ⟨p,(mem p).mpr ⟨0,by omega,.start⟩⟩
  exact ⟨q,(mem _).mp hq,fun r h => best r ((mem r).mpr h)⟩

private theorem pair_closed_bounded {p : List α} {z a x : α} (legal : p.Chain' (fun u v => e u v = true))
    (sym : ∀ u v, e u v = true → e v u = true)
    (hz : IsEnd p z) (ha : IsEnd p a) (ne : z≠a) (adj : e z a = true) (hx : x ∈ p) :
    ∃ q n, n < p.length ∧ Rotations e n p q ∧ IsEnd q x := by
  rcases hz with h|h <;> rcases ha with h'|h'
  · exact False.elim (ne (Option.some.inj (h.symm.trans h')))
  · exact closed_expose_bounded legal h h' (sym _ _ adj) hx
  · exact closed_expose_bounded legal h' h adj hx
  · exact False.elim (ne (Option.some.inj (h.symm.trans h')))

/-- A crossing edge suffices: from any given simple path occupying one side
of that edge, rotations expose a neighbour of an unvisited vertex. -/
theorem square_factor_extend_bounded (g : SquareSystem e) (p : List α)
    (nd : p.Nodup) (legal : p.Chain' (fun u v => e u v = true))
    (cut : ∃ x ∈ p, ∃ y ∉ p, e x y = true) :
    ∃ q z w n, n ≤ 2*p.length ∧ Rotations e n p q ∧ IsEnd q z ∧ w ∉ p ∧ e z w = true := by
  classical
  by_contra none
  obtain ⟨c,hc,w,hw,hcw⟩ := cut
  have pos : 0 < p.length := List.length_pos_iff.mpr (fun he => by simp [he] at hc)
  obtain ⟨q,⟨n,nb,steps⟩,maximum⟩ := max_efficient (e := e) g.M p
  have hr := steps.reach
  have lenq := (reach_perm hr).length_eq
  have nb' : n ≤ p.length := by
    have := matchCount_double_le g.M g.involM q ((reach_perm hr).nodup_iff.mpr nd)
    omega
  have in_path {r z x j} (reach : Rotations e j p r) (ok : j ≤ 2*p.length)
      (endz : IsEnd r z) (h : e z x = true) : x ∈ r := by
    apply Classical.byContradiction
    intro out
    exact none ⟨r,z,x,j,ok,reach,endz,fun h' => out ((reach_perm reach.reach).mem_iff.mpr h'),h⟩
  have saturated {r j} (reach : Rotations e j p r) (bound : j ≤ 2*matchCount g.M r+1)
      (best : matchCount g.M q ≤ matchCount g.M r) {z} (hz : IsEnd r z) : Uses r z (g.M z) := by
    apply Classical.byContradiction
    intro miss
    have ha := (g.adj_iff z (g.M z)).mpr (.inr (.inr rfl))
    have ok : j ≤ 2*p.length := by
      have hl := (reach_perm reach.reach).length_eq
      have := matchCount_double_le g.M g.involM r ((reach_perm reach.reach).nodup_iff.mpr nd)
      omega
    obtain ⟨r',step,more⟩ := mate_rotation_gain hz (in_path reach ok hz ha) (g.m_ne z) miss ha g.involM
    have contradiction := maximum r' ⟨j+1,by omega,reach.trans step⟩
    omega
  have nq := (reach_perm hr).nodup_iff.mpr nd
  have lq := reach_path g.sym legal hr
  have nonempty : q ≠ [] := fun eq => by simpa [eq] using ((reach_perm hr).mem_iff.mpr hc)
  obtain ⟨z,hzhead⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr nonempty)
  have hz : IsEnd q z := Or.inl hzhead
  have matchz := saturated steps (by omega) le_rfl hz
  obtain ⟨a,b,y,za,zb,ab,ea,eb,ma,mb,ya,yb,na,nb⟩ := g.around z
  have other {k} (zk : z≠k) (ek : e z k = true) : ¬IsEnd q k := by
    intro hk
    obtain ⟨r,j,hj,rr,endc⟩ := pair_closed_bounded lq g.sym hz hk zk ek ((reach_perm hr).mem_iff.mpr hc)
    exact none ⟨r,c,w,n+j,by omega,steps.trans rr,endc,hw,hcw⟩
  have inward {k} (zk : z≠k) (ek : e z k = true) (mk : g.M z ≠ k)
      (ns : ∀ u, e k u = true → u=z ∨ u=y ∨ u=g.M k) : Uses q y k := by
    have never := other zk ek
    obtain ⟨u,v,ne,hu,hv⟩ := interior_two nq (in_path steps (by omega) hz ek)
      (fun head => never (.inl head)) (fun tail => never (.inr tail))
    have nz {l} (h : Uses q k l) : l≠z := by
      intro same; subst l
      have ends := not_end_of_two nq mk matchz (uses_symm h)
      exact hz.elim ends.1 ends.2
    rcases (ns u (uses_legal g.sym lq hu)).resolve_left (nz hu) with he|he
    · exact uses_symm (he ▸ hu)
    rcases (ns v (uses_legal g.sym lq hv)).resolve_left (nz hv) with hf|hf
    · exact uses_symm (hf ▸ hv)
    · exact False.elim (ne (he.trans hf.symm))
  have uy := inward za ea ma na
  have vy := inward zb eb mb nb
  obtain ⟨r,k,hk,step,hey,balance⟩ := front_pivot nq hz ab uy vy ea eb
  have sep {s t : α} (st : g.M s ≠ t) : g.M t ≠ s := by
    intro hh; have h := congrArg g.M hh; rw [g.involM] at h; exact st h.symm
  have hz' : g.M k ≠ z := sep (hk.elim (fun hh => hh ▸ ma) (fun hh => hh ▸ mb))
  have hy' : g.M k ≠ y := sep (hk.elim (fun hh => hh ▸ ya) (fun hh => hh ▸ yb))
  have same := matchCount_neutral g.M g.involM balance hz' hy'
  have must := saturated (steps.trans step) (by omega) (le_of_eq same.symm) hey
  have old : ¬Uses q y (g.M y) := fun hh => (neighbors_of_two nq ab uy vy hh).elim ya yb
  have mem : s(y,g.M y) ∈ edges q + {s(k,z)} := by
    rw [balance]; exact Multiset.mem_add.mpr (Or.inl must)
  rcases Multiset.mem_add.mp mem with he|he
  · exact old he
  · have hj : s(y,g.M y) = s(k,z) := Multiset.mem_singleton.mp he
    rcases Sym2.eq_iff.mp hj with ⟨he,hm⟩|⟨_,hm⟩
    · exact hz' (he ▸ hm)
    · exact (hk.elim (fun h => h ▸ ya) (fun h => h ▸ yb)) hm

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.square_factor_extend_bounded
