import LongTailGeometry
import LongTailDescent
import PuncturedShieldPort
import SeparatedPostTurn
namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private PosaExchange.join_edges from DoubleShortcut
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget
variable {α ι : Type} {e : α → α → Bool}

private theorem across_seam {K S : List α} {w x r : α} (nd : (K++S).Nodup)
    (wk : w∈K) (xs : x∈S) (root : S.head?=some r) (used : Uses (K++S) w x) : x=r := by
  have dis := (List.nodup_append.mp nd).2.2
  have kn : K≠[] := by rintro rfl; cases wk
  rw [Uses,PosaExchange.join_edges (List.getLast?_eq_getLast kn) root,
    Multiset.mem_add,Multiset.mem_add,Multiset.mem_singleton] at used
  rcases used with (old|joint)|young
  · exact (dis (uses_mem_right (show Uses K w x from old)) xs).elim
  · exact (Sym2.eq_iff.mp joint).elim And.right (fun rev=>
      (dis wk (rev.1 ▸ List.mem_of_mem_head? (Option.mem_def.mpr root))).elim)
  · exact (dis wk (uses_mem (show Uses S w x from young))).elim

/-- If a suffix rooted outside a pentagon contains exactly four of its
ports, the fifth is the hole or the opposite endpoint of the whole path. -/
theorem missing_is_hole_or_tip (g : Frame α ι e) {K S : List α} {h w r : α}
    (nd : (K++S).Nodup) (leg : EdgeChain e (K++S)) (span : ∀v,v≠h → v∈K++S)
    (head : S.head?=some r) (outside : g.block r≠g.block w) (away : w∉S)
    (one : ∀v,g.block v=g.block w → v∉S → v=w) : w=h ∨ (K++S).head?=some w := by
  classical
  by_cases hole : w=h
  · exact .inl hole
  right
  have full := span w hole
  have wk := (List.mem_append.mp full).resolve_right away
  have sn : S≠[] := by rintro rfl; simp at head
  have tail : (K++S).getLast?≠some w := by
    rw [List.getLast?_append_of_ne_nil _ sn]
    exact fun eqv=>away (List.mem_of_getLast? eqv)
  by_contra no
  obtain ⟨a,b,ab,ea,eb⟩ := interior_two nd full no tail
  have forced {x} (used : Uses (K++S) w x) : x=g.mate w := by
    have ed := uses_legal g.symm leg used
    rcases (g.adj _ _).mp ed with matchEdge|rim
    · exact matchEdge
    have xs : x∈S := Classical.byContradiction (fun absent => by
      have same := one x rim.1.symm absent
      exact Bool.noConfusion ((g.loopless w).symm.trans (same ▸ ed)))
    exact (outside ((across_seam nd wk xs head used) ▸ rim.1.symm)).elim
  exact ab ((forced ea).trans (forced eb).symm)

/-- A rooted arrival in the four occupied ports either certifies the outer
port immediately or closes the whole path at the missing fifth port. -/
theorem four_ports_reach_outer [DecidableEq α] (g : Frame α ι e) {K S Q : List α}
    {h f r z w : α} (nd : (K++S).Nodup) (legal : EdgeChain e (K++S))
    (span : ∀v,v≠h → v∈K++S) (safe : ¬Uses (K++S) f (g.mate f))
    (head : S.head?=some r) (root : g.block r≠g.block (g.mate f)) (mateMem : g.mate f∈S)
    (wb : g.block w=g.block (g.mate f)) (away : w∉S) (alive : w≠h)
    (one : ∀v,g.block v=g.block w → v∉S → v=w)
    (run : ShieldRoot g f S Q) (tip : Q.getLast?=some z) (loc : g.block z=g.block (g.mate f)) :
    ∃V, Reach (withoutEdge e f (g.mate f)) (K++S) V ∧ IsEnd V (g.mate f) := by
  classical
  let k := withoutEdge e f (g.mate f)
  have go := rooted_prefix K run.deleted
  have perm := reach_perm run.ordinary.reach
  have ns := (List.nodup_append.mp nd).2.1
  have edgeS := (List.chain'_append.mp legal).2.1
  have unused : ¬Uses S f (g.mate f) := fun used=>safe (CubicTrap.PentagonFactor.prefix_uses K used)
  have sq : ¬Uses Q (g.mate f) (g.mate (g.mate f)) := by
    rw [g.invol]
    exact fun used=>CubicTrap.PentagonFactor.ShieldRoot.safe run unused (uses_symm used)
  have qn : Q≠[] := by rintro rfl; simp at tip
  have zlast := (List.getLast?_append_of_ne_nil K qn).trans tip
  rcases port_or_rim_exit g (run.ordinary.head.trans head) tip (perm.nodup_iff.mpr ns)
    (reach_path g.symm edgeS run.ordinary.reach) sq (perm.mem_iff.mpr mateMem)
    loc.symm (fun eqv=>root (eqv.trans loc)) ⟨w,wb.trans loc.symm,fun m=>away (perm.mem_iff.mp m)⟩
    with found|exit
  · exact ⟨_,go.reach,.inr (found ▸ zlast)⟩
  obtain ⟨v,bv,mv,ed⟩ := exit
  have vw := one v ((bv.trans loc).trans wb.symm) (fun ins=>mv (perm.mem_iff.mpr ins))
  subst v
  have oldhead := (missing_is_hole_or_tip g nd legal span head
    (fun eqv=>root (eqv.trans wb)) away one).resolve_left alive
  have clear : k z w=true := by
    simp only [k,withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
    exact same_block_unmarked g bv
  have sy : ∀ a b,k a b=true → k b a=true := by
    intro a b ab
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ab ⊢
    exact ⟨g.symm _ _ ab.1,fun eqv=>ab.2 (Sym2.eq_swap.trans eqv)⟩
  have law := reach_path sy (CubicTrap.PentagonFactor.guarded_chain _ _ legal safe) go.reach
  obtain ⟨V,n,_,rr,en⟩ := closed_expose_bounded law (go.head.trans oldhead) zlast clear
      (List.mem_append_right K (perm.mem_iff.mpr mateMem))
  exact ⟨V,tailReach go.reach rr.reach,en⟩

/-- In a simple quotient the far port and the hole's mate go to different blocks. -/
theorem outer_block_away_from_hole (g : Frame α ι e) (simple : g.simplePorts)
    (H : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) : g.block (g.mate (H.f i)) ≠ g.block h := by
  intro eqv
  have same := simple (H.f i) (H.f 0) (CubicTrap.PentagonFactor.rim_blocks g H i)
    (eqv.trans (congrArg g.block center).symm)
  have impossible := H.f.injective same
  rcases far with rfl|rfl <;> contradiction

theorem four_ports_complete [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {K S Q : List α} {r z w : α}
    (nd : (K++S).Nodup) (legal : EdgeChain e (K++S)) (span : ∀v,v∈K++S ↔ v≠h)
    (safe : ¬Uses (K++S) (H.f i) (g.mate (H.f i)))
    (head : S.head?=some r) (root : g.block r≠g.block (g.mate (H.f i)))
    (mateMem : g.mate (H.f i)∈S) (wb : g.block w=g.block (g.mate (H.f i)))
    (away : w∉S) (alive : w≠h) (one : ∀v,g.block v=g.block w → v∉S → v=w)
    (run : ShieldRoot g (H.f i) S Q) (tip : Q.getLast?=some z)
    (loc : g.block z=g.block (g.mate (H.f i))) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (K++S) := by
  obtain ⟨V,rr,en⟩ := four_ports_reach_outer g nd legal (fun x=>(span x).2) safe head root mateMem
    wb away alive one run tip loc
  exact ShieldEndpoint.reached_outer_completes G g rep H center far nd legal span safe rr en

/-- If removing the outer-mate block cuts every eligible quotient cycle,
a punctured tail either makes an allowed exterior contact or the original
path admits the complete one-exchange repair. -/
theorem feedback_return_or_complete [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) {K S : List α} {r : α}
    (nd : (K++S).Nodup) (legal : EdgeChain e (K++S)) (span : ∀v,v∈K++S ↔ v≠h)
    (safe : ¬Uses (K++S) (H.f i) (g.mate (H.f i))) (head : S.head?=some r)
    (long : 2≤S.length) (root : g.block r≠g.block (g.mate (H.f i)))
    (inside : g.mate (H.f i)∈S) (missing : ∃w,g.block w=g.block (g.mate (H.f i)) ∧ w∉S)
    (forest : (g.quotientGraph.induce (denseComplement g S r {g.block (g.mate (H.f i))})).IsAcyclic) :
    UsableGrowth g (H.f i) S ∨ HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (K++S) := by
  classical
  let f := H.f i
  let b := g.block (g.mate f)
  by_cases grow : UsableGrowth g f S
  · exact .inl grow
  right
  have ns := (List.nodup_append.mp nd).2.1
  have ls := (List.chain'_append.mp legal).2.1
  have ss : ¬Uses S f (g.mate f) := fun u=>safe (CubicTrap.PentagonFactor.prefix_uses K u)
  have hit : b∈shieldBlocks g f S := by
    by_contra miss
    have inc : shieldBlocks g f S ⊆ denseComplement g S r {b} := by
      intro t ht
      exact ⟨or_iff_not_imp_left.mpr (usable_four_in_trapped_block g head ns ls grow ht),
        fun eqv=>miss ((Set.mem_singleton_iff.mp eqv) ▸ ht)⟩
    obtain ⟨j,cycle,cy⟩ := (usable_or_quotient_cycle g simple f ns ls long ss).resolve_left grow
    let emb := g.quotientGraph.induceHomOfLE inc
    exact forest (cycle.map emb.toHom) (cy.map emb.injective)
  obtain ⟨Q,z,rr,tip,loc⟩ := hit
  have zb : g.block z=g.block (g.mate f) := loc
  have ms : ∃w,g.block w=g.block z ∧ w∉S := by simpa only [zb] using missing
  have atMate := trapped_arrival g head ns ls ss rr tip grow inside zb.symm (fun eqv=>root (eqv.trans zb)) ms
  have lift := rooted_prefix K rr.deleted
  have qn : Q≠[] := by rintro rfl; cases tip
  exact ShieldEndpoint.reached_outer_completes G g rep H center far nd legal span safe lift.reach
    (.inr ((List.getLast?_append_of_ne_nil _ qn).trans (atMate ▸ tip)))

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.missing_is_hole_or_tip
#print axioms CubicTrap.PentagonFactor.ShieldPort.four_ports_reach_outer
#print axioms CubicTrap.PentagonFactor.ShieldPort.four_ports_complete
#print axioms CubicTrap.PentagonFactor.ShieldPort.feedback_return_or_complete
