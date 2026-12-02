import PentCut
import PentDeparture
import PentPortUnique
import PentQuiet
import PentEscapeFrame

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating RootMoves

variable {α ι : Type} {e : α → α → Bool}

private theorem boundary_of_end {β : Type} {R : β → β → Prop} {p q : β}
    (S : Finset β) (inside : p ∈ S) (outside : q ∉ S) (walk : Relation.ReflTransGen R p q) :
    ∃ x ∈ S, ∃ y ∉ S, R x y := by
  induction walk with
  | refl => exact (outside inside).elim
  | @tail x y prev step ih =>
    by_cases hx : x ∈ S
    · exact ⟨x,hx,y,outside,step⟩
    · exact ih hx

/-- The moving end can depart an occupied pentagon via two distinct matching
ports. Before the final crossing, the exact matching signature is unchanged. -/
theorem two_port_routes (g : Frame α ι e) {p : List α} {z : α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true))
    (last : p.getLast?=some z) (size : 2 ≤ p.length)
    (sealed : ∀ r x, Quiet g p r → r.getLast?=some x → ∀ a, e x a=true → a∈r)
    (leave : ∃ t y, Rooted e p t ∧ t.getLast?=some y ∧ g.block y ≠ g.block z) :
    ∃ u v, u≠v ∧ (∃ r t, Quiet g p r ∧ Cross g r t u) ∧
      (∃ r t, Quiet g p r ∧ Cross g r t v) := by
  classical
  let S := p.permutations.toFinset.filter (Quiet g p)
  let N := fun r : List α => (rightMoves e r).toFinset.erase r
  have ms {r} : r ∈ S ↔ Quiet g p r := by
    simp only [S,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right, fun hh => ⟨reach_perm hh.root.reach,hh⟩⟩
  have mn {r t} : t ∈ N r ↔ t≠r ∧ t ∈ rightMoves e r := by simp [N]
  have props {r} (hr : r ∈ S) :
      r.Perm p ∧ r.Nodup ∧ r.Chain' (fun x y => e x y=true) := by
    have h := (ms.mp hr).root.reach
    exact ⟨reach_perm h,(reach_perm h).nodup_iff.mpr nd,reach_path g.symm legal h⟩
  have haslast {r} (hr : r ∈ S) : ∃ x, r.getLast?=some x := by
    have len := (props hr).1.length_eq
    have ne : r ≠ [] := by intro he; rw [he] at len; simp only [List.length_nil] at len; omega
    exact ⟨r.getLast ne,List.getLast?_eq_getLast ne⟩
  have sym : ∀ r ∈ S, ∀ t ∈ S, t ∈ N r → r ∈ N t := by
    intro r hr t _ h
    obtain ⟨x,hx⟩ := haslast hr
    exact mn.mpr ⟨(mn.mp h).1.symm,right_move_inverse g.symm (props hr).2.2 hx
      (g.loopless x) (mn.mp h).2⟩
  have degree : ∀ r ∈ S, (N r).card = 2 := by
    intro r hr
    obtain ⟨x,hx⟩ := haslast hr
    have len := (props hr).1.length_eq
    have present := sealed r x (ms.mp hr) hx
    obtain ⟨t,u,ne,nt,nu,ht,hu,all⟩ :=
      proper_right_two_frame g (props hr).2.1 (props hr).2.2 hx (by omega) present
    have eq : N r = {t,u} := by
      ext v; simp only [mn,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun ⟨nv,hv⟩ => (all v hv).resolve_left nv,
        fun h => h.elim (fun a => a ▸ ⟨nt,ht⟩) (fun a => a ▸ ⟨nu,hu⟩)⟩
    simp [eq,ne]
  obtain ⟨s,y,run,ey,far⟩ := leave
  have out : s ∉ S := by
    intro ins
    have bb := Quiet.block g legal (ms.mp ins)
    rw [last,ey] at bb
    exact far (Option.some.inj bb).symm
  obtain ⟨a,ha,b,hb,m⟩ := boundary_of_end S (ms.mpr .refl) out run
  have ab : b ∈ N a := mn.mpr ⟨fun eq => hb (eq ▸ ha),m⟩
  obtain ⟨c,hc,d,hd,cd,diff⟩ := second_boundary S N sym
    (fun x _ hh => (mn.mp hh).1 rfl) degree ha hb ab
  have cross {r t} (hr : r ∈ S) (ht : t ∉ S) (move : t ∈ N r) : ∃ u, Cross g r t u := by
    apply cross_of_move g (props hr).2.1 (props hr).2.2 (mn.mp move).2
    exact fun eq => ht (ms.mpr ((ms.mp hr).tail ⟨(mn.mp move).2,eq⟩))
  obtain ⟨u,cu⟩ := cross ha hb ab
  obtain ⟨v,cv⟩ := cross hc hd cd
  refine ⟨u,v,?_,⟨a,b,ms.mp ha,cu⟩,⟨c,d,ms.mp hc,cv⟩⟩
  rintro rfl
  have same := cross_unique g (props hc).2.1 (props ha).2.1 (props hc).2.2 (props ha).2.2
    ((props hc).1.trans (props ha).1.symm) ((ms.mp hc).root.head.trans (ms.mp ha).root.head.symm)
    ((ms.mp hc).signature.symm.trans (ms.mp ha).signature) cv cu
  exact diff (Prod.ext same.1 same.2)

/-- A rooted path can expose an unvisited vertex without changing its matching
edges, or it can leave through either of two distinct matching edges. -/
theorem two_routes_local (g : Frame α ι e) {p : List α} {z : α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true))
    (last : p.getLast?=some z) (size : 2 ≤ p.length) :
    (∃ q y x, Quiet g p q ∧ q.getLast?=some y ∧ x ∉ p ∧ e y x=true) ∨
    ∃ u v, u≠v ∧ (∃ r t, Quiet g p r ∧ Cross g r t u) ∧
      (∃ r t, Quiet g p r ∧ Cross g r t v) := by
  classical
  by_cases ok : ∃ q y x, Quiet g p q ∧ q.getLast?=some y ∧ x ∉ p ∧ e y x=true
  · exact .inl ok
  right
  apply two_port_routes g nd legal last size
  · intro r x quiet tail a edge
    apply Classical.byContradiction
    intro absent
    exact ok ⟨r,x,a,quiet,tail,fun hp => absent ((reach_perm quiet.root.reach).mem_iff.mpr hp),edge⟩
  · rcases PentEscape.frame_escape g p z nd legal last with ⟨x,out,edge⟩|⟨_,q,y,_,run,ey,far⟩
    · exact (ok ⟨p,z,x,.refl,last,out,edge⟩).elim
    · exact ⟨q,y,rooted_run run,ey,far⟩

theorem two_routes (g : Frame α ι e) {p : List α} {z : α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true))
    (last : p.getLast?=some z) (size : 2 ≤ p.length) (stuck : ¬ CanGrowRight e p) :
    ∃ u v, u≠v ∧ (∃ r t, Quiet g p r ∧ Cross g r t u) ∧
      (∃ r t, Quiet g p r ∧ Cross g r t v) := by
  rcases two_routes_local g nd legal last size with ⟨q,y,x,quiet,ey,out,edge⟩|routes
  · exact (stuck ⟨q,y,x,quiet.root,ey,out,edge⟩).elim
  · exact routes

theorem route_departure (g : Frame α ι e) {p q t : List α} {z u : α}
    (legal : p.Chain' (fun x y => e x y = true)) (last : p.getLast?=some z)
    (quiet : Quiet g p q) (cross : Cross g q t u) : Departure g p (g.block z) u := by
  obtain ⟨src,dst⟩ := cross_blocks cross
  have hb := (quiet.block g legal).trans src
  rw [last] at hb
  exact ⟨(Option.some.inj hb).symm,t,quiet.root.tail cross.move,dst⟩

theorem two_ports (g : Frame α ι e) {p : List α} {z : α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true))
    (last : p.getLast?=some z) (size : 2 ≤ p.length) (stuck : ¬ CanGrowRight e p) :
    ∃ u v, u≠v ∧ Departure g p (g.block z) u ∧ Departure g p (g.block z) v := by
  obtain ⟨u,v,ne,⟨q,t,h,c⟩,⟨q',t',h',c'⟩⟩ := two_routes g nd legal last size stuck
  exact ⟨u,v,ne,route_departure g legal last h c,route_departure g legal last h' c'⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.two_port_routes
