import OrderCycle
import ProtectedDrop
import StrandMetric
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes RootMoves
open private CubicTrap.PentagonFactor.StrandRoutes.turn_cases from StrandMetric
open private CubicTrap.PentagonFactor.SaturatedRouting.exit_drop from SaturatedAccess
variable {α ι : Type} {e : α → α → Bool}

def wordOf (s : Order) : List Port := [s.k,s.a,s.b,s.c,s.z]

private def recenter {m : α→α} (C : Rim e m) (z : Port) : Rim e m where
  f := ⟨fun i => C.f (z+i),fun _ _ eqv => add_left_cancel (C.f.injective eqv)⟩
  external i j := C.external _ _
  adj i x := by
    change e (C.f (z+i)) x=true ↔ x=C.f (z+(i-1)) ∨ x=C.f (z+(i+1)) ∨ x=m (C.f (z+i))
    simpa [add_sub_assoc,add_assoc] using C.adj (z+i) x

def WordShape (g : Frame α ι e) (C : Rim e g.mate) (P : List α) (s : Order) : Prop :=
  s.valid=true ∧ HasPairing g C P s.k s.a s.b s.c s.z

theorem arbitrary_word_shape (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {z : Port}
    (nd : P.Nodup) (leg : EdgeChain e P) (endz : P.getLast?=some (C.f z))
    (sat : ∀j, Uses P (C.f j) (g.mate (C.f j))) :
    ∃s, WordShape g C P s ∧ s.z=z := by
  let D := recenter C z
  have tip : P.getLast?=some (D.f 0) := by simpa [D,recenter] using endz
  obtain ⟨k,a,b,c,A,X,Y,n,ka,bc,head,eqn⟩ := saturated_strands_of_last g D nd leg tip (fun i => sat (z+i))
  let s : Order := ⟨z+k,z+a,z+b,z+c,z⟩
  refine ⟨s,⟨?_,A,X,Y,head,?_⟩,rfl⟩
  · have mapped := n.map (f:=fun j => z+j) (fun _ _ h => add_left_cancel h)
    simp only [List.map_cons,List.map_nil,add_zero] at mapped
    simp only [Order.valid,s,near,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨mapped,?_⟩,?_⟩
    · rcases ka with h|h
      · exact .inr (by rw [h,add_sub_assoc])
      · exact .inl (by rw [h,add_assoc])
    · rcases bc with h|h
      · exact .inr (by rw [h,add_sub_assoc])
      · exact .inl (by rw [h,add_assoc])
  · simpa [s,D,recenter,path,Strand.verts] using eqn

theorem word_order (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {s : Order}
    (nd : P.Nodup) (h : WordShape g C P s) : portOrder C P=wordOf s :=
  pairing_projection g C nd h.2

theorem word_exit (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {s : Order}
    (leg : EdgeChain e P) (shape : WordShape g C P s) (t : Port)
    (ok : exitMask s.k (s.a,s.b) (s.c,s.z) t=true) : MateAccess g P (C.f t) := by
  obtain ⟨v,A,X,Y,ha,rfl⟩ := shape
  simp only [Order.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  have nd : (wordOf s).Nodup := v.1.1
  obtain ⟨Q,pm,hd,cost,lg,sig,out⟩ := (realize_at_root g C A ⟨(s.a,s.b),X⟩ ⟨(s.c,s.z),Y⟩ ha leg).2
    ((port_table _ _ _ _ _ nd t).2.trans ok)
  obtain ⟨T,m,hl,drop⟩ := CubicTrap.PentagonFactor.SaturatedRouting.exit_drop g lg out
  exact ⟨Q,T,pm,hd,cost,lg,sig,m,hl,drop⟩

/-- An abstract saturated word transition. The prefix length cannot reach
five when the distinguished right tip is fixed by an opposite-end turn. -/
def WordStep (s t : Order) : Prop :=
  t=s ∨ (near s.z s.k=true ∧ t=s.allTurn) ∨ (near s.z s.b=true ∧ t=s.tailTurn) ∨
  (t.z=s.z ∧ ∃n : Fin 6,wordOf t=((wordOf s).take n).reverse++(wordOf s).drop n)

theorem word_step (g : Frame α ι e) (C : Rim e g.mate) {P Q : List α} {s t : Order}
    (nd : P.Nodup) (hs : WordShape g C P s) (ht : WordShape g C Q t)
    (lastP : P.getLast?=some (C.f s.z)) (lastQ : Q.getLast?=some (C.f t.z))
    (move : HaarPentagon.EndTurn e P Q) : WordStep s t := by
  have reach : Reach e P Q := move.elim (fun m => .right .start m)
    (fun m => by simpa only [List.reverse_reverse] using Reach.left Reach.start m)
  have nq := (reach_perm reach).nodup_iff.mpr nd
  have sw := word_order g C nd hs
  have tw := word_order g C nq ht
  have unique : Function.Injective wordOf := by rintro ⟨a,b,c,d,v⟩ ⟨aa,bb,cc,dd,vv⟩ eqv; simpa [wordOf] using eqv
  rcases move with m|m
  · obtain ⟨v,A,X,Y,ha,defP⟩ := hs
    change P=s.path C A X Y at defP
    subst P
    rcases CubicTrap.PentagonFactor.StrandRoutes.turn_cases g C s A X Y ha v nd m with same|⟨adj,all⟩|⟨adj,tail⟩|⟨_,bad⟩|⟨_,bad⟩
    · exact .inl (unique ((same ▸ tw).symm.trans sw))
    · right;left;refine ⟨adj,unique (tw.symm.trans (pairing_projection g C nq ?_))⟩
      exact ⟨A,Y.reverse,X.reverse,ha,all⟩
    · right;right;left;refine ⟨adj,unique (tw.symm.trans (pairing_projection g C nq ?_))⟩
      exact ⟨A,X,Y.reverse,ha,tail⟩
    all_goals exact (C.external _ _ (Option.some.inj (bad.symm.trans lastQ))).elim
  · obtain ⟨n,hn,sp⟩ := opposite_prefix C m
    have fix := (right_change m).1
    simp only [List.head?_reverse,lastP,lastQ,Option.some.injEq] at fix
    rw [sw] at hn sp
    refine .inr (.inr (.inr ⟨(C.f.injective fix).symm,⟨n,?_⟩,tw.symm.trans sp⟩))
    simpa [wordOf] using Nat.lt_succ_of_le hn

/-- As long as the five boundary edges survive a rotation, the end that
started in this block stays in it. -/
theorem saturated_end_persists (g : Frame α ι e) (C : Rim e g.mate) {P Q : List α}
    (nd : P.Nodup) (leg : EdgeChain e P) {z : Port} (last : P.getLast?=some (C.f z))
    (sat : ∀j, Uses P (C.f j) (g.mate (C.f j))) (next : ∀j, Uses Q (C.f j) (g.mate (C.f j)))
    (move : HaarPentagon.EndTurn e P Q) : ∃i, Q.getLast?=some (C.f i) := by
  rcases move with right|left
  · obtain ⟨x,y,pv⟩:=move_data last (g.loopless _) right
    have rim {i} (xport : x=C.f i) : ∃j, Q.getLast?=some (C.f j) := by
      obtain ⟨l,t,idp,_⟩ := pv.2.2
      have lp : EdgeChain e (l++x::y::t) := idp ▸ leg
      have xy := (List.chain'_cons.mp (List.chain'_append.mp lp).2.1).1
      rcases (C.adj i y).mp (xport ▸ xy) with a|a|a
      · exact ⟨_,a ▸ pv.last⟩
      · exact ⟨_,a ▸ pv.last⟩
      · have ne : C.f z≠y := fun eqv => C.external i z (a.symm.trans eqv.symm)
        exact (pv.deletes_successor nd ne (by simpa [xport,a] using next i)).elim
    rcases (C.adj _ _).mp pv.2.1 with a|a|a
    · exact rim a
    · exact rim a
    · by_cases same : y=C.f z
      · exact ⟨z,same ▸ pv.last⟩
      · have inv:=pv.inverse g.symm leg
        have nq:=(reach_perm (Reach.right Reach.start right)).nodup_iff.mpr nd
        exact (inv.deletes_successor nq same (by simpa [a] using uses_symm (sat z))).elim
  · exact ⟨z,(by simpa using (right_change left).1.symm : Q.getLast?=P.getLast?).trans last⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.saturated_end_persists
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.word_step
