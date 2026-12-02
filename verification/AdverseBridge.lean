import FourPortOrientation
import SeparatedPostTurn

namespace CubicTrap.PentagonFactor.ShieldEndpoint
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape

variable {α ι : Type} {e k : α → α → Bool}

/-- Keep an entire prepared tail intact until its right tip sees the prefix.
A turn at the last prefix vertex exposes the tail root at once. An earlier
pivot reverses the cut, allowing the opposite tip to expose that same root. -/
theorem return_across_predecessor {K T U : List α} {w a z d : α}
    (head : K.head?=some w) (last : K.getLast?=some a) (root : T.head?=some z)
    (prep : Rooted k T U) (tip : U.getLast?=some d) (arc : k w a=true)
    (contact : ∃x∈K, k d x=true) :
    ∃n≤2, ∃V, Rotations k n (K++U) V ∧ IsEnd V z := by
  have ur := prep.head.trans root
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp ur
  obtain ⟨L,ks⟩ := List.getLast?_eq_some_iff.mp last
  subst K
  obtain ⟨x,entry,edge⟩ := contact
  have dst : ((L++[a])++z::tail).getLast?=some d :=
    (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).trans tip
  rcases List.mem_append.mp entry with prior|atA
  · obtain ⟨I,M,rfl⟩:=List.append_of_mem prior
    let R := I ++ x::(M++a::z::tail).reverse
    have first : R∈rightMoves k (((I++x::M)++[a])++z::tail) := by
      rw [rightMoves,dst]
      exact turnsFrom_iff.mpr ⟨I,x,M++a::z::tail,by simp,edge,rfl⟩
    have right : Rooted k (((I++x::M)++[a])++z::tail) R := .single first
    have initialHead : ((((I++x::M)++[a])++z::tail)).head?=some w := by
      rw [List.head?_append_of_ne_nil _ (by rintro eq; simp [eq] at head)]
      exact head
    have atw : R.reverse.getLast?=some w := by simpa only [List.getLast?_reverse] using right.head.trans initialHead
    let W := M ++ a::(z::(tail++x::I.reverse)).reverse
    have turn : Pivot k R.reverse w a z W := ⟨atw,arc,M,tail++x::I.reverse,
      by simp [R,List.reverse_append,List.append_assoc],rfl⟩
    have rr : Rotations k 1 (((I++x::M)++[a])++z::tail) R := .right .start first
    refine ⟨2,by decide,W.reverse,by simpa using Rotations.left rr turn.move,.inl ?_⟩
    simpa only [List.head?_reverse] using turn.last
  · have eqv : x=a := List.mem_singleton.mp atA
    subst x
    let V := L++a::(z::tail).reverse
    have rot : Pivot k ((L++[a])++z::tail) d a z V := ⟨dst,edge,L,tail,by simp,rfl⟩
    exact ⟨1,by decide,V,.right .start rot.move,.inr rot.last⟩

/-- A protected return from any preparation rooted at the outer shield
endpoint to the preceding arm suffices for full repair. The original
opposite tip must see the predecessor of that root. -/
theorem prepared_return_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {P K T U : List α} {w a d : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x, x∈P ↔ x≠h)
    (safe : ¬Uses P (H.f i) (g.mate (H.f i)))
    (arrived : Reach (withoutEdge e (H.f i) (g.mate (H.f i))) P (K++T))
    (head : K.head?=some w) (last : K.getLast?=some a) (root : T.head?=some (g.mate (H.f i)))
    (prep : Rooted (withoutEdge e (H.f i) (g.mate (H.f i))) T U) (tip : U.getLast?=some d)
    (arc : withoutEdge e (H.f i) (g.mate (H.f i)) w a=true)
    (contact : ∃x∈K, withoutEdge e (H.f i) (g.mate (H.f i)) d x=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨_,_,Q,turns,ends⟩:=return_across_predecessor head last root prep tip arc contact
  have r:=tailReach (tailReach arrived (rooted_prefix K prep).reach) turns.reach
  exact reached_outer_completes G g rep H center far nd leg span safe r ends


/-- If the opposite tip meets the predecessor of a neighbour of the
first tip, one turn closes the path. Every prescribed vertex can then
be exposed by rotations alone. In the adverse outer segment the
predecessor is the third port and the closing vertex is the fourth. -/
theorem contact_before_closing_port (sym : ∀a b,k a b=true → k b a=true)
    (L R : List α) {v b d w t : α} (legal : EdgeChain k (L++v::b::R))
    (head : (L++v::b::R).head?=some w) (tip : (L++v::b::R).getLast?=some d)
    (contact : k d v=true) (close : k b w=true) (present : t∈L++v::b::R) :
    ∃n≤(L++v::b::R).length,∃Q, Rotations k n (L++v::b::R) Q ∧ IsEnd Q t := by
  let P := L++v::b::R
  let C := L++v::(b::R).reverse
  have pv : Pivot k P d v b C := ⟨tip,contact,L,R,rfl,rfl⟩
  have go : Rooted k P C := .single pv.move
  have pm := reach_perm go.reach
  obtain ⟨Q,n,lim,rr,seen⟩ := closed_expose_bounded (reach_path sym legal go.reach)
    (go.head.trans head) pv.last close (pm.mem_iff.mpr present)
  have start : Rotations k 1 P C := .right .start pv.move
  refine ⟨1+n,?_,Q,start.trans rr,seen⟩
  change 1+n≤P.length
  have len := pm.length_eq
  omega

/-- An arbitrary rooted preparation below the closing port is allowed.
Contact with its immediate predecessor yields a cycle on the full
support, from which the hole's matching neighbour can be exposed. -/
theorem prepared_closing_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) {P L T U : List α} {h f v b w d : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x,x∈P ↔ x≠h)
    (arrived : Reach (withoutEdge e f (g.mate f)) P (L++v::T))
    (head : (L++v::T).head?=some w) (root : T.head?=some b)
    (prep : Rooted (withoutEdge e f (g.mate f)) T U) (tip : U.getLast?=some d)
    (contact : withoutEdge e f (g.mate f) d v=true) (close : e b w=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp (prep.head.trans root)
  have go : Rooted (withoutEdge e f (g.mate f)) (L++v::T) (L++v::b::R) := by
    simpa only [List.append_assoc,List.singleton_append] using rooted_prefix (L++[v]) prep
  have reach := CubicTrap.PentagonFactor.Reach.change_relation (tailReach arrived go.reach)
    (fun _ _=>withoutEdge_le _ _ _)
  have last : (L++v::b::R).getLast?=some d := by
    simpa only [List.append_assoc,List.singleton_append] using
      (List.getLast?_append_of_ne_nil (L++[v]) (List.cons_ne_nil b R)).trans tip
  have diff : g.mate h≠h := fun eq=>g.outside h (congrArg (fun x=>(g.coord x).1) eq)
  have seen := (reach_perm reach).mem_iff.mpr ((span (g.mate h)).mpr diff)
  obtain ⟨_,_,Q,turns,ends⟩ := contact_before_closing_port g.symm L R (reach_path g.symm leg reach)
    (go.head.trans head) last (withoutEdge_le _ _ _ contact) close seen
  have allReach := tailReach reach turns.reach
  exact LongTail.terminal_full G h rep nd span ⟨Q,Q,allReach,.refl _,
    ⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩,reach_path g.symm leg allReach,g.mate h,ends,
    (g.adj _ _).mpr (.inl (g.invol h).symm)⟩

/-- If the opposite tip sees the shared rim neighbour of the hole's mate
and the marked far port, a favourable orientation of the inner strand
exposes the hole's mate in one turn. In the other orientation a contact
in the prefix is still covered by the two-turn cut reversal. -/
theorem middle_contact_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {P K T U : List α} {w a d u : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x, x∈P ↔ x≠h)
    (safe : ¬Uses P (H.f i) (g.mate (H.f i)))
    (arrived : Reach (withoutEdge e (H.f i) (g.mate (H.f i))) P (K++T))
    (head : K.head?=some w) (last : K.getLast?=some a) (root : T.head?=some (g.mate (H.f i)))
    (prep : Rooted (withoutEdge e (H.f i) (g.mate (H.f i))) T U) (tip : U.getLast?=some d)
    (arc : withoutEdge e (H.f i) (g.mate (H.f i)) w a=true)
    (edge : withoutEdge e (H.f i) (g.mate (H.f i)) d u=true)
    (location : u∈K ∨ ∃L R, K++U=L++u::H.f 0::R) : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  rcases location with inPrefix|⟨L,R,form⟩
  · exact prepared_return_repairs G g rep H center far nd leg span safe arrived head last root prep tip arc
      ⟨u,inPrefix,edge⟩
  · let k := withoutEdge e (H.f i) (g.mate (H.f i))
    have nonempty : U≠[] := by rintro rfl; cases tip
    have old : (K++U).getLast?=some d := (List.getLast?_append_of_ne_nil _ nonempty).trans tip
    let V := L++u::(H.f 0::R).reverse
    have pv : Pivot k (K++U) d u (H.f 0) V := ⟨old,edge,L,R,form,rfl⟩
    have run := tailReach arrived (rooted_prefix K prep).reach
    have reach := CubicTrap.PentagonFactor.Reach.change_relation (Reach.right run pv.move) (fun _ _=>withoutEdge_le _ _ _)
    exact LongTail.terminal_full G h rep nd span ⟨V,V,reach,.refl _,⟨edges V,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm leg reach,H.f 0,.inr pv.last,(H.adj 0 _).mpr (.inr (.inr center.symm))⟩

end CubicTrap.PentagonFactor.ShieldEndpoint
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.return_across_predecessor
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.prepared_return_repairs
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.contact_before_closing_port
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.middle_contact_repairs
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.prepared_closing_repairs
