import SaturatedAccess
import ArcExits
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

def Gate {m : α→α} (B : Rim e m) (h z : α) := e z h=true ∨ e z (B.f 0)=true ∨ e z (m (B.f 3))=true

/-- Uses one exchange, preserving all matching edges, and at most n
postexchange rotations. No preliminary rotation is required here. -/
def GateFinish (g : Frame α ι e) (P : List α) (h : α) (n : ℕ) : Prop :=
  ∃ Q, P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧
    ∃ j≤n, ∃ T z, Rotations e j Q T ∧ T.getLast?=some z ∧ e z h=true

theorem GateFinish.full (g : Frame α ι e) {P : List α} {h : α} {n : ℕ} (ok : GateFinish g P h n) :
    TwoExchangeExposure e P h := by
  obtain ⟨Q,pm,cost,chain,_,_,_,T,z,run,last,hit⟩ := ok
  exact ⟨P,Q,.start,pm,cost,chain,T,z,run.reach,.inr last,hit⟩

/-- The final d and B₂ pivots, using any chord relation admitting these
two specified chords, while retaining all the path edges necessary for the pivots. -/
private theorem last_pair (g : Frame α ι e) (B : Rim e g.mate) (K F : List α) (cut : α→α→Bool) {z : α}
    (kl : K.getLast?=some (g.mate (B.f 3))) (fh : F.head?=some (B.f 2)) (fl : F.getLast?=some z)
    (hit : cut z (g.mate (B.f 3))=true) (rimEdge : cut (B.f 3) (B.f 2)=true) :
    ∃ T, Rotations cut 2 ((K++farArc B)++F) T ∧ T.getLast?=some (B.f 1) := by
  obtain ⟨J,rfl⟩ := List.getLast?_eq_some_iff.mp kl
  obtain ⟨T,eqF⟩ := List.head?_eq_some_iff.mp fh
  let d := g.mate (B.f 3)
  let tail := B.f 4::B.f 0::B.f 1::F
  let Q := J++d::(B.f 3::tail).reverse
  have last := (List.getLast?_append_of_ne_nil (((J++[d])++farArc B)) (by rintro rfl; simp at fl)).trans fl
  have first : Pivot cut (((J++[d])++farArc B)++F) z d (B.f 3) Q :=
    ⟨last,hit,J,tail,by simp [tail,farArc,List.append_assoc],rfl⟩
  let G := J++[d]++T.reverse
  let S := G++B.f 2::[B.f 3,B.f 4,B.f 0,B.f 1]
  have eqQ : Q=G++B.f 2::B.f 1::[B.f 0,B.f 4,B.f 3] := by
    simp [Q,G,tail,eqF,List.reverse_cons,List.append_assoc]
  have next : Pivot cut Q (B.f 3) (B.f 2) (B.f 1) S :=
    ⟨first.last,rimEdge,G,[B.f 0,B.f 4,B.f 3],eqQ,rfl⟩
  exact ⟨S,.right (.right .start first.move) next.move,next.last⟩

private theorem finish_gate (g : Frame α ι e) (B : Rim e g.mate) (K F : List α) {h z : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (fh : F.head?=some (B.f 2))
    (fl : F.getLast?=some z) (gate : Gate B h z) :
    ∃ n≤2, ∃T y, Rotations e n ((K++farArc B)++F) T ∧ T.getLast?=some y ∧ e y h=true := by
  have see : e (B.f 1) h=true := (B.adj 1 _).mpr (.inr (.inr hole.symm))
  rcases gate with hit|hit|hit
  · exact ⟨0,by decide,_,z,.start,(List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at fl)).trans fl,hit⟩
  · obtain ⟨T,turn,last⟩ := arc_at_zero B K F fl hit
    exact ⟨1,by decide,T,_,turn,last,see⟩
  · obtain ⟨T,turn,last⟩ := last_pair g B K F e kl fh fl hit ((B.adj 3 _).mpr (.inl rfl))
    exact ⟨2,by decide,T,_,turn,last,see⟩

private theorem lift_change (g : Frame α ι e) {pre S Q : List α} {a b : α}
    (edge : e a b=true) (pl : pre.getLast?=some a) (sh : S.head?=some b) (qh : Q.head?=some b)
    (l : EdgeChain e (pre++S)) (lg : EdgeChain e Q)
    (cost : AtMost 2 S Q) (keep : matchingEdges g.mate S=matchingEdges g.mate Q) :
    AtMost 2 (pre++S) (pre++Q) ∧ EdgeChain e (pre++Q) ∧
      matchingEdges g.mate (pre++S)=matchingEdges g.mate (pre++Q) := by
  classical
  have old := PosaExchange.join_edges pl sh
  have new := PosaExchange.join_edges pl qh
  obtain ⟨com,cut,put,os,ns,c,p⟩ := cost
  refine ⟨⟨edges pre+{s(a,b)}+com,cut,put,?_,?_,c,p⟩,
    PosaExchange.joins (List.chain'_append.mp l).1 lg pl qh edge,?_⟩
  · rw [old,os]; abel
  · rw [new,ns]; abel
  · change (edges (pre++S)).filter _=(edges (pre++Q)).filter _
    rw [old,new]; simp only [Multiset.filter_add]
    unfold matchingEdges at keep
    rw [keep]

private theorem lift_move (front : List α) {S T : List α} (mv : T∈rightMoves e S) :
    front++T∈rightMoves e (front++S) := by
  cases h : S.getLast? with
  | none => simp [rightMoves,h] at mv
  | some z =>
    rw [rightMoves,h] at mv
    obtain ⟨l,x,r,sp,hit,tp⟩ := turnsFrom_iff.mp mv
    rw [rightMoves,List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at h),h]
    exact turnsFrom_iff.mpr ⟨front++l,x,r,by simp [sp,List.append_assoc],hit,by simp [tp,List.append_assoc]⟩

/-- From a locally exposed rim port of the saturated arm, the three
contacts cost respectively zero, one, or two further rotations. -/
theorem tip_gate (g : Frame α ι e) (B : Rim e g.mate) (K S : List α) {h z : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (legal : EdgeChain e ((K++farArc B)++S)) (access : TipAccess g S z) (gate : Gate B h z) :
    GateFinish g ((K++farArc B)++S) h 2 := by
  obtain ⟨Q,pm,head,cost,leg,sig,tail⟩ := access
  let pre := K++farArc B
  have pl : pre.getLast?=some (B.f 1) := (List.getLast?_append_of_ne_nil _ (by simp [farArc])).trans rfl
  obtain ⟨co,lg,same⟩ := lift_change g ((B.adj 1 _).mpr (.inr (.inl rfl))) pl sh (head.trans sh) legal leg cost sig
  exact ⟨pre++Q,pm.append_left pre,co,lg,same,finish_gate g B K Q hole kl (head.trans sh) tail gate⟩

/-- To reach the matching mate, first take one turn inside the rewired arm.
The three contacts therefore require at most three postexchange rotations. -/
theorem mate_gate (g : Frame α ι e) (B : Rim e g.mate) (K S : List α) {h z : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (legal : EdgeChain e ((K++farArc B)++S)) (access : MateAccess g S z) (gate : Gate B h (g.mate z)) :
    GateFinish g ((K++farArc B)++S) h 3 := by
  obtain ⟨Q,T,pm,head,cost,leg,sig,move,last,_⟩ := access
  let pre := K++farArc B
  have pl : pre.getLast?=some (B.f 1) := (List.getLast?_append_of_ne_nil _ (by simp [farArc])).trans rfl
  obtain ⟨co,lg,same⟩ := lift_change g ((B.adj 1 _).mpr (.inr (.inl rfl))) pl sh (head.trans sh) legal leg cost sig
  have first : Rotations e 1 (pre++Q) (pre++T) := .right .start (lift_move pre move)
  have th : T.head?=some (B.f 2) := (right_change move).1.symm.trans (head.trans sh)
  obtain ⟨n,small,V,y,rest,vlast,hit⟩ := finish_gate g B K T hole kl th last gate
  exact ⟨pre++Q,pm.append_left pre,co,lg,same,1+n,by omega,V,y,first.trans rest,vlast,hit⟩

/-- When the newly exposed mate sees the hole, just the local exit
rotation is required after the exchange. -/
theorem mate_hole_one (g : Frame α ι e) (B : Rim e g.mate) (K S : List α) {h z : α}
    (sh : S.head?=some (B.f 2)) (legal : EdgeChain e ((K++farArc B)++S))
    (access : MateAccess g S z) (hit : e (g.mate z) h=true) :
    GateFinish g ((K++farArc B)++S) h 1 := by
  obtain ⟨Q,T,pm,head,cost,leg,sig,move,last,_⟩ := access
  let pre := K++farArc B
  have pl : pre.getLast?=some (B.f 1) := (List.getLast?_append_of_ne_nil _ (by simp [farArc])).trans rfl
  obtain ⟨co,lg,same⟩ := lift_change g ((B.adj 1 _).mpr (.inr (.inl rfl))) pl sh (head.trans sh) legal leg cost sig
  have first : Rotations e 1 (pre++Q) (pre++T) := .right .start (lift_move pre move)
  exact ⟨pre++Q,pm.append_left pre,co,lg,same,1,by decide,pre++T,g.mate z,first,
    (List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at last)).trans last,hit⟩

/-- The exact local classification yields a single-exchange three-gate test
on every normalized path with a saturated endpoint in its port-2 arm. -/
theorem saturated_arm_gates (g : Frame α ι e) (B C : Rim e g.mate) (K S : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (nd : S.Nodup) (leg : EdgeChain e ((K++farArc B)++S))
    (tail : S.getLast?=some (C.f 0)) (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) :
    ∃ k a b c : Port, [k,a,b,c,0].Nodup ∧
      (∀t, tipMask k (a,b) (c,0) t=true → Gate B h (C.f t) → GateFinish g ((K++farArc B)++S) h 2) ∧
      (∀t, exitMask k (a,b) (c,0) t=true → Gate B h (g.mate (C.f t)) → GateFinish g ((K++farArc B)++S) h 3) := by
  obtain ⟨k,a,b,c,d,_,inside,out,_⟩ := saturated_exposures g C nd (List.chain'_append.mp leg).2.1 tail sat
  exact ⟨k,a,b,c,d,fun t ok => tip_gate g B K S hole kl sh leg (inside t ok),
    fun t ok => mate_gate g B K S hole kl sh leg (out t ok)⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.saturated_arm_gates
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.GateFinish.full
