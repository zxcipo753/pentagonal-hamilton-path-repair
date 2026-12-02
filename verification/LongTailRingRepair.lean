import PentFourLocal
import RotationProduct
import CycleContact
import ProtectedArm
import TerminalCycle
import SwitchRecut
import HoleFullProtocol

namespace CubicTrap.PentagonFactor.LongTail
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.SwitchGeometry.split_used from SwitchRecut

variable {α : Type} {e k : α → α → Bool}

/-- The edge to open can be an old path edge or the edge closing the ring. -/
def RingEdge (C : List α) (u v : α) : Prop :=
  Uses C u v ∨ (C.head? = some u ∧ C.getLast? = some v) ∨
    (C.head? = some v ∧ C.getLast? = some u)

private def Opens (e : α → α → Bool) (C : List α) (u v : α) : Prop :=
  ∃ W, C.Perm W ∧ AtMost 1 C W ∧ EdgeChain e W ∧ W.head? = some u ∧ W.getLast? = some v

private theorem open_forward (sym : ∀ x y, e x y = true → e y x = true)
    (L R : List α) {u v c a : α} (front : L.head? = some c) (back : R.getLast? = some a)
    (lu : L.getLast? = some u) (rv : R.head? = some v)
    (leg : EdgeChain e (L ++ R)) (close : e c a = true) : Opens e (L ++ R) u v := by
  have nl : L ≠ [] := by rintro rfl; cases lu
  have nr : R ≠ [] := by rintro rfl; cases rv
  have parts := List.chain'_append.mp leg
  refine ⟨L.reverse ++ R.reverse, (List.reverse_perm L).symm.append (List.reverse_perm R).symm,?_,
    PosaExchange.joins (List.chain'_reverse.mpr (parts.1.imp fun _ _ edge => sym _ _ edge))
      (List.chain'_reverse.mpr (parts.2.1.imp fun _ _ edge => sym _ _ edge))
      (by simpa using front) (by simpa using back) close, ?_, ?_⟩
  · refine ⟨edges L + edges R, {s(u,v)}, {s(c,a)}, ?_, ?_, by simp, by simp⟩
    · rw [PosaExchange.join_edges lu rv]; abel
    · rw [PosaExchange.join_edges (show L.reverse.getLast? = some c by simpa using front)
        (show R.reverse.head? = some a by simpa using back), reverse_edges, reverse_edges]; abel
  · rwa [List.head?_append_of_ne_nil _ (by simpa using nl),List.head?_reverse]
  · rwa [List.getLast?_append_of_ne_nil _ (by simpa using nr),List.getLast?_reverse]

private theorem opens_flip {C : List α} {u v : α} (cert : Opens e C.reverse u v) :
    Opens e C u v := by
  obtain ⟨W,perm,cost,leg,hd,last⟩ := cert
  exact ⟨W,(List.reverse_perm _).symm.trans perm,by simpa only [AtMost,reverse_edges] using cost,
    leg,hd,last⟩

private theorem open_in_order (sym : ∀ x y, e x y = true → e y x = true)
    (D S : List α) {u v c a : α}
    (front : (D ++ u :: v :: S).head? = some c) (back : (D ++ u :: v :: S).getLast? = some a)
    (leg : EdgeChain e (D ++ u :: v :: S)) (close : e c a = true) :
    Opens e (D ++ u :: v :: S) u v := by
  let L := D ++ [u]
  let R := v :: S
  have eqv : L ++ R = D ++ u :: v :: S := by simp [L,R]
  have nl : L ≠ [] := by simp [L]
  have nr : R ≠ [] := List.cons_ne_nil _ _
  rw [← eqv] at front back leg ⊢
  rw [List.head?_append_of_ne_nil _ nl] at front
  rw [List.getLast?_append_of_ne_nil _ nr] at back
  exact open_forward sym L R front back (by simp [L]) rfl leg close

private theorem open_at_edge (sym : ∀ x y, e x y = true → e y x = true)
    {C : List α} {c a u v : α} (front : C.head? = some c) (back : C.getLast? = some a)
    (leg : EdgeChain e C) (close : e c a = true) (uv : RingEdge C u v) : Opens e C u v := by
  have trivial (P : List α) : AtMost 1 P P := ⟨edges P,0,0,by simp,by simp,by simp,by simp⟩
  rcases uv with edge | ⟨hu,tv⟩ | ⟨hv,tu⟩
  · rcases CubicTrap.SwitchGeometry.split_used edge with ⟨D,S,rfl⟩|⟨D,S,rfl⟩
    · exact open_in_order sym D S front back leg close
    · apply opens_flip
      have eqv : (D ++ v :: u :: S).reverse = S.reverse ++ u :: v :: D.reverse := by simp
      have hd : (D ++ v :: u :: S).reverse.head? = some a := by simpa only [List.head?_reverse] using back
      have tl : (D ++ v :: u :: S).reverse.getLast? = some c := by simpa only [List.getLast?_reverse] using front
      have lg := List.chain'_reverse.mpr (leg.imp fun _ _ ed => sym _ _ ed)
      rw [eqv] at hd tl lg ⊢
      exact open_in_order sym _ _ hd tl lg (sym _ _ close)
  · exact ⟨C,.refl _,trivial C,leg,hu,tv⟩
  · apply opens_flip
    exact ⟨C.reverse,.refl _,trivial _,List.chain'_reverse.mpr (leg.imp fun _ _ ed => sym _ _ ed),
      by simpa using tu, by simpa using hv⟩

/-- A reachable opposite tip z can reattach to any vertex u of the closed
prefix C. Either cyclic neighbour of u can be prescribed as the new free
endpoint. The exchange itself can use the previously protected edge. -/
theorem repair_at_ring_edge (sym : ∀ x y, e x y = true → e y x = true)
    (sub : ∀ x y, k x y = true → e x y = true) (C B : List α) {c a s z u v h : α}
    (front : C.head? = some c) (back : C.getLast? = some a) (root : B.head? = some s)
    (close : e c a = true) (leg : EdgeChain e (C.reverse ++ B))
    {T : List α} (prep : Rooted k B T) (tip : T.getLast? = some z)
    (cross : e z u = true) (edge : RingEdge C u v) (exit : e v h = true) :
    TerminalRepair e (C.reverse ++ B) h := by
  have full := (rooted_prefix C.reverse prep).reach
  have access := CubicTrap.PentagonFactor.Reach.change_relation full sub
  have now := List.chain'_append.mp (reach_path sym leg access)
  have cap := (List.chain'_reverse.mp now.1).imp (fun _ _ adj => sym _ _ adj)
  obtain ⟨W,perm,cost,path,wu,wv⟩ := open_at_edge sym front back cap close edge
  have nr : W ≠ [] := by rintro rfl; cases wv
  have ts := prep.head.trans root
  refine ⟨C.reverse ++ T,T ++ W,access,List.perm_append_comm.trans
    ((List.Perm.refl T).append ((List.reverse_perm _).trans perm)),?_,
    PosaExchange.joins now.2.1 path tip wu cross,v,
    .inr ((List.getLast?_append_of_ne_nil _ nr).trans wv),exit⟩
  obtain ⟨shared,r,t,old,new,hr,ht⟩ := cost
  refine ⟨shared + edges T,r + {s(c,s)},t + {s(z,u)},?_,?_,?_,?_⟩
  · rw [PosaExchange.join_edges (show C.reverse.getLast? = some c by simpa using front)
      ts,reverse_edges,old]; abel
  · rw [PosaExchange.join_edges tip wu,new]; abel
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega
  · simp only [Multiset.card_add,Multiset.card_singleton]; omega
/-- In a simple quotient a far port of the hole-partner block, and its
external mate, have no surviving neighbour adjacent to the hole. -/
theorem far_edge_has_no_exit [DecidableEq α] {ι : Type} (g : Frame α ι e)
    (simple : g.simplePorts) (H : Rim e g.mate) {h u v : α}
    (center : H.f 0 = g.mate h) {i : Fin 5} (far : i = 2 ∨ i = 3)
    (endpt : u = H.f i ∨ u = g.mate (H.f i))
    (edge : withoutEdge e (H.f i) (g.mate (H.f i)) u v = true) : e v h = false := by
  let f := H.f i
  have fb : g.block f = g.block (g.mate h) :=
    (CubicTrap.PentagonFactor.rim_blocks g H _).trans (congrArg g.block center)
  have diff : f ≠ g.mate h := by
    intro eqv
    have bad := H.f.injective (eqv.trans center.symm)
    rcases far with rfl|rfl <;> contradiction
  have rem : e f (g.mate h) ≠ true := by
    intro hit
    rw [←center] at hit
    rcases (H.adj i _).mp hit with m|m|m
    · have bad := H.f.injective m; rcases far with rfl|rfl <;> contradiction
    · have bad := H.f.injective m; rcases far with rfl|rfl <;> contradiction
    · exact H.external i 0 m.symm
  have ext : g.block (g.mate f) ≠ g.block h := fun b => diff
    (simple f (g.mate h) fb (by rwa [g.invol]))
  change withoutEdge e f (g.mate f) u v = true at edge
  simp only [withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at edge
  have different : v ≠ g.mate u := by
    rintro rfl
    rcases endpt with rfl|rfl
    · exact edge.2 (Sym2.eq_swap ..)
    · exact edge.2 (by rw [g.invol])
  have same : g.block u = g.block v := ((g.adj u v).mp edge.1 |>.resolve_left different).1
  cases eqv : e v h with
  | false => rfl
  | true =>
    rcases (g.adj h v).mp (g.symm _ _ eqv) with mate|⟨home,_⟩
    · rw [mate] at same
      rcases endpt with rfl|rfl
      · exact (rem (mate ▸ edge.1)).elim
      · exact (g.outside f (same.trans fb.symm)).elim
    · rcases endpt with rfl|rfl
      · exact (g.outside h (fb.symm.trans (same.trans home.symm))).elim
      · exact (ext (same.trans home.symm)).elim

/-- At a product cut every crossing from a reachable opposite tip uses the
marked edge. A protected neighbour of its endpoint on the ring cannot expose
the hole at once when this edge is the canonical far matching edge. -/
theorem sealed_ring_has_no_direct_exit [DecidableEq α] {ι : Type} (g : Frame α ι e)
    (simple : g.simplePorts) (H : Rim e g.mate) {h : α}
    (center : H.f 0 = g.mate h) {i : Fin 5} (far : i = 2 ∨ i = 3)
    {C B T : List α} {z u v : α}
    (closed : AvoidsPrefix (withoutEdge e (H.f i) (g.mate (H.f i))) B C)
    (run : Rooted (withoutEdge e (H.f i) (g.mate (H.f i))) B T)
    (tip : T.getLast? = some z) (uc : u ∈ C) (cross : e z u = true)
    (cyclic : withoutEdge e (H.f i) (g.mate (H.f i)) u v = true) : e v h = false := by
  have blocked := closed T z run tip u uc
  simp only [withoutEdge,cross,Bool.true_and,decide_eq_false_iff_not,not_not] at blocked
  rcases Sym2.eq_iff.mp blocked with eqv|eqv
  · exact far_edge_has_no_exit g simple H center far (.inl eqv.1) cyclic
  · exact far_edge_has_no_exit g simple H center far (.inr eqv.1) cyclic

/-- A verified terminal exchange with designated exit gives the complete
labelled protocol on an ordering missing exactly one vertex. -/
theorem terminal_full (G : SimpleGraph α) (h : α)
    (rep : ∀ x y, e x y = true ↔ G.Adj x y) {P : List α} (nd : P.Nodup)
    (span : ∀ v, v ∈ P ↔ v ≠ h) (cert : TerminalRepair e P h) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  obtain ⟨U,V,run,perm,cost,legal,z,ends,edge⟩ := cert
  have eqv : HoleSubdivision.HoleGraph.edge G = e := by
    funext x y
    by_cases ed : e x y = true
    · simp [HoleSubdivision.HoleGraph.edge,ed,(rep x y).mp ed]
    · simp [HoleSubdivision.HoleGraph.edge,(rep x y).not.mp ed,Bool.eq_false_iff.mpr ed]
  have pv := perm.symm.trans (reach_perm run)
  exact ⟨U,V,eqv.symm ▸ run,perm,cost,legal.imp (fun x y => (rep x y).mp),
    HoleSubdivision.HoleGraph.exposure_hamilton G h rep (pv.nodup_iff.mpr nd) legal
      (fun x => pv.mem_iff.trans (span x)) ⟨V,z,.start,ends,edge⟩⟩

end CubicTrap.PentagonFactor.LongTail
#print axioms CubicTrap.PentagonFactor.LongTail.repair_at_ring_edge
#print axioms CubicTrap.PentagonFactor.LongTail.sealed_ring_has_no_direct_exit
#print axioms CubicTrap.PentagonFactor.LongTail.terminal_full
