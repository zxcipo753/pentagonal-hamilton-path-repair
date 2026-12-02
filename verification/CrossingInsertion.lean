import ProtectedArmInsertion
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open CubicTrap.HaarPentagon
variable {α ι : Type} {e k : α → α → Bool}

/-- Rotate the recipient tip to a donor pivot. In the reverse reading
of the resulting path, the suffix beginning at that pivot joins the recipient. -/
private theorem recut (A B V : List α) {x q z : α} (last : V.getLast?=some z)
    (contact : k z q=true) :
    (A.reverse++(x::(V++q::B))).reverse∈rightMoves k ((A++q::B).reverse++(x::V)) := by
  have endV : ((A++q::B).reverse++(x::V)).getLast?=some z := by
    rw [show (A++q::B).reverse++(x::V)=((A++q::B).reverse++[x])++V by simp]
    rw [List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at last),last]
  rw [rightMoves,endV]
  apply turnsFrom_iff.mpr
  refine ⟨B.reverse,q,A.reverse++(x::V),?_,contact,?_⟩ <;> simp [List.reverse_append,List.append_assoc]

/-- The donor starts with its own root's mate on its side of the seam. An
independently prepared chord transfers that mate and exposes a tip in its block
in the same protected turn. One exchange then exposes the centre. -/
theorem transfer_and_insert [DecidableEq α] (g : Frame α ι e) (L R A B V : List α)
    {x u q y z f : α} (head : A.head?=some u) (tip : A.getLast?=some y)
    (loc : g.block y=g.block (g.mate u)) (own : g.mate u∈q::B)
    (donor : Rooted (withoutEdge e f (g.mate f)) L (A++q::B))
    (recipient : Rooted (withoutEdge e f (g.mate f)) R V)
    (last : V.getLast?=some z) (other : R.head?≠some (g.mate u))
    (contact : withoutEdge e f (g.mate f) z q=true)
    (distinct : s(f,g.mate f)≠s(u,g.mate u))
    (nd : (L.reverse++(x::R)).Nodup) (lg : EdgeChain e (L.reverse++(x::R)))
    (safe : ¬Uses (L.reverse++(x::R)) f (g.mate f)) :
    let P:=L.reverse++(x::R); let T:=(A.reverse++(x::(V++q::B))).reverse
    g.mate u ∈ L ∧ g.mate u ∉ R ∧
    GuardedTurns e (fun s => ¬Uses s f (g.mate f)) P T ∧
    ∃Q, T.Perm Q ∧ AtMost 2 T Q ∧ Q.head?=some x ∧ EdgeChain e Q ∧ ¬Uses Q f (g.mate f) := by
  dsimp only
  have both : Reach (withoutEdge e f (g.mate f)) (L.reverse++(x::R))
      ((A++q::B).reverse++(x::V)) := by
    simpa only [List.append_assoc,List.singleton_append] using
      join_rooted_arms L [x] R (A++q::B) V donor recipient
  have turn := Reach.right both (recut A B V (x:=x) last contact)
  have trace := shielded_trace safe turn
  have real := trace.reach
  let T:=A.reverse++(x::(V++q::B))
  have endSafe : ¬Uses T f (g.mate f) := by
    have guarded : ∀{S}, GuardedTurns e (fun s => ¬Uses s f (g.mate f)) (L.reverse++(x::R)) S →
        ¬Uses S f (g.mate f) := by
      intro S r
      cases r with
      | refl => exact safe
      | tail _ step => exact step.2
    simpa only [Uses,reverse_edges,T] using guarded trace
  have nr : T.Nodup := List.nodup_reverse.mp ((reach_perm real).nodup_iff.mpr nd)
  have legal : EdgeChain e T := (List.chain'_reverse.mp (reach_path g.symm lg real)).imp (fun _ _ ed => g.symm _ _ ed)
  have vn : V≠[] := by rintro rfl; simp at last
  obtain ⟨Q,perm,cost,ex,leg,unused⟩ := partner_block_splice g A (V++q::B) head tip loc
    (List.mem_append_right _ own) (by
      rw [List.head?_append_of_ne_nil _ vn,recipient.head];exact other) nr legal distinct endSafe
  have old : g.mate u∈L := (reach_perm donor.reach).mem_iff.mp (List.mem_append_right _ own)
  exact ⟨old,fun mem => (List.nodup_append.mp nd).2.2 (List.mem_reverse.mpr old) (.tail x mem),
    trace,Q,(List.reverse_perm _).trans perm,by simpa only [AtMost,reverse_edges] using cost,ex,leg,unused⟩

/-- At a neighbour of the omitted vertex, the transfer certificate yields an
exchange repair on the original graph and the specified original path. -/
theorem transfer_completes [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (L R A B V : List α) {P : List α} {x u q y z f h : α}
    (rep : ∀i j, e i j=true ↔ G.Adj i j) (nd : P.Nodup) (lg : EdgeChain e P)
    (span : ∀a, a∈P ↔ a≠h) (sees : e x h=true)
    (reach : Reach e P (L.reverse++(x::R)))
    (safe : ¬Uses (L.reverse++(x::R)) f (g.mate f))
    (head : A.head?=some u) (tip : A.getLast?=some y) (loc : g.block y=g.block (g.mate u))
    (own : g.mate u∈q::B) (donor : Rooted (withoutEdge e f (g.mate f)) L (A++q::B))
    (recipient : Rooted (withoutEdge e f (g.mate f)) R V) (last : V.getLast?=some z)
    (other : R.head?≠some (g.mate u)) (contact : withoutEdge e f (g.mate f) z q=true)
    (distinct : s(f,g.mate f)≠s(u,g.mate u)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨_,_,guard,Q,pm,cost,ex,legal,_⟩ := transfer_and_insert g L R A B V head tip loc own
    donor recipient last other contact distinct ((reach_perm reach).nodup_iff.mpr nd)
    (reach_path g.symm lg reach) safe
  exact TwoExchangeExposure.full G h rep nd span
    ⟨_,Q,tailReach reach guard.reach,pm,cost,legal,Q,x,.start,.inl ex,sees⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.transfer_and_insert
#print axioms CubicTrap.PentagonFactor.transfer_completes
