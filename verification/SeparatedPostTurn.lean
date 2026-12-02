import LongTailRingRepair
import AdverseExchange

namespace CubicTrap.PentagonFactor.ShieldEndpoint
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.used_oriented from PentSaturation
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut

variable {α ι : Type} {e : α → α → Bool}

/-- An exchange on the current path gives the specified endpoint at once. -/
def Direct (e : α → α → Bool) (P : List α) (x : α) : Prop :=
  ∃ Q, P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ IsEnd Q x

private theorem Direct.flip {P : List α} {x : α} (ok : Direct e P.reverse x) : Direct e P x := by
  obtain ⟨Q,perm,cost,law,tip⟩ := ok
  exact ⟨Q,(List.reverse_perm _).symm.trans perm,by simpa only [AtMost,reverse_edges] using cost,law,tip⟩

private theorem follows (L R : List α) {p f u : α} (nd : (L++p::f::R).Nodup)
    (used : Uses (L++p::f::R) f u) (diff : p≠u) : ∃T, R=u::T := by
  have form : (L++[p])++f::R = L++p::f::R := by simp
  have side := (CubicTrap.Alternating.split_uses (L++[p]) R f u (form ▸ nd)).mp (form ▸ used)
  obtain le|ri := side
  · simp [diff] at le
  · exact List.head?_eq_some_iff.mp ri

private theorem five_segment {P : List α} {p f u t v : α}
    (nd : P.Nodup) (vertices : [p,f,u,t,v].Nodup)
    (pf : Uses P p f) (fu : Uses P f u) (ut : Uses P u t) (tv : Uses P t v) :
    ∃ O L R, (O=P ∨ O=P.reverse) ∧ O=L++p::f::u::t::v::R := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at vertices
  have run {O : List α} (on : O.Nodup) (xy : Uses O f u) (yz : Uses O u t)
      (zw : Uses O t v) (L R : List α) (sh : O=L++p::f::R) :
      ∃ L' R', O=L'++p::f::u::t::v::R' := by
    subst O
    obtain ⟨T,rfl⟩ := follows L R on xy (by tauto)
    have sh : (L++[p])++f::u::T=L++p::f::u::T := by simp
    obtain ⟨W,rfl⟩ := follows (L++[p]) T (sh ▸ on) (sh ▸ yz) (by tauto)
    have sj : (L++[p,f])++u::t::W=L++p::f::u::t::W := by simp
    obtain ⟨Z,rfl⟩ := follows (L++[p,f]) W (sj ▸ on) (sj ▸ zw) (by tauto)
    exact ⟨L,Z,rfl⟩
  rcases CubicTrap.PentagonFactor.used_oriented pf with ⟨L,R,sh⟩|⟨L,R,sh⟩
  · obtain ⟨A,B,ok⟩ := run nd fu ut tv L R sh
    exact ⟨P,A,B,.inl rfl,ok⟩
  · have flip {a b} (h : Uses P a b) : Uses P.reverse a b := by simpa only [Uses,reverse_edges] using h
    obtain ⟨A,B,ok⟩ := run (List.nodup_reverse.mpr nd) (flip fu) (flip ut) (flip tv)
      R.reverse L.reverse (by simp [sh,List.reverse_append,List.append_assoc])
    exact ⟨P.reverse,A,B,.inr rfl,ok⟩

/-- Cut out a segment and attach its entry port to the initial end of the
path. Its exit port becomes free. -/
private theorem prepend_middle (sym : ∀x y,e x y=true → e y x=true)
    {U M D : List α} {p f t v z : α} (ul : U.getLast?=some p) (mh : M.head?=some f)
    (ml : M.getLast?=some t) (dh : D.head?=some v) (head : U.head?=some z)
    (leg : EdgeChain e ((U++M)++D)) (bypass : e p v=true) (attach : e z f=true) :
    ((U++M)++D).Perm ((M.reverse++U)++D) ∧ AtMost 2 ((U++M)++D) ((M.reverse++U)++D) ∧
      EdgeChain e ((M.reverse++U)++D) ∧ ((M.reverse++U)++D).head?=some t := by
  have nm : M≠[] := by rintro rfl; cases mh
  have nu : U≠[] := by rintro rfl; cases ul
  have l := List.chain'_append.mp leg
  have k := List.chain'_append.mp l.1
  have edM : EdgeChain e M.reverse := List.chain'_reverse.mpr (k.2.1.imp fun _ _ ed=>sym _ _ ed)
  have rm : M.reverse.getLast?=some f := by simpa using mh
  have mid := (List.getLast?_append_of_ne_nil U nm).trans ml
  have newlast := (List.getLast?_append_of_ne_nil M.reverse nu).trans ul
  refine ⟨(List.perm_append_comm.trans ((List.reverse_perm M).symm.append (.refl U))).append (.refl D),
    ?_,PosaExchange.joins (PosaExchange.joins edM k.1 rm head (sym _ _ attach)) l.2.1 newlast dh bypass,?_⟩
  · refine ⟨edges U+edges M+edges D,{s(p,f)}+{s(t,v)},{s(f,z)}+{s(p,v)},?_,?_,by simp,by simp⟩
    · rw [PosaExchange.join_edges mid dh,PosaExchange.join_edges ul mh]; abel
    · rw [PosaExchange.join_edges newlast dh,PosaExchange.join_edges rm head,reverse_edges]; abel
  · simp only [List.append_assoc,List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr nm),
      List.head?_reverse,ml]

private theorem move_arc (sym : ∀x y,e x y=true → e y x=true) (L R : List α)
    {p f u t v z : α} (leg : EdgeChain e (L++p::f::u::t::v::R))
    (tip : IsEnd (L++p::f::u::t::v::R) z) (bypass : e p v=true)
    (attach : e z f=true) : Direct e (L++p::f::u::t::v::R) t := by
  let U := L++[p]
  let M := [f,u,t]
  let D := v::R
  have form : (U++M)++D=L++p::f::u::t::v::R := by simp [U,M,D,List.append_assoc]
  have ne : U≠[] := by simp [U]
  have ul : U.getLast?=some p := by simp [U]
  rw [←form] at leg tip ⊢
  rcases tip with start|last
  · have hd : U.head?=some z := by
      simpa only [List.append_assoc,List.head?_append_of_ne_nil _ ne] using start
    obtain ⟨perm,cost,law,endp⟩ := prepend_middle sym ul (show M.head?=some f from rfl)
      (show M.getLast?=some t from rfl) (show D.head?=some v from rfl) hd leg bypass attach
    exact ⟨_,perm,cost,law,.inl endp⟩
  · have tl : D.getLast?=some z := by
      simpa only [List.getLast?_append_of_ne_nil _ (show D≠[] from List.cons_ne_nil _ _)] using last
    obtain ⟨perm,cost,law,endp⟩ := shift_middle ul (show M.head?=some f from rfl)
      (show M.getLast?=some t from rfl) (show D.head?=some v from rfl) tl leg bypass attach
    exact ⟨_,perm,cost,law,.inr endp⟩

/-- Four used rim edges determine the port order up to reversal. A tip
joined to its second port can relocate the three middle vertices and expose
the fourth port, irrespective of which side of the block holds the tip. -/
theorem relocate_arc (sym : ∀x y,e x y=true → e y x=true)
    {P : List α} {p f u t v z : α} (nd : P.Nodup) (leg : EdgeChain e P)
    (vs : [p,f,u,t,v].Nodup) (pf : Uses P p f) (fu : Uses P f u)
    (ut : Uses P u t) (tv : Uses P t v) (tip : IsEnd P z)
    (bypass : e p v=true) (attach : e z f=true) : Direct e P t := by
  obtain ⟨O,L,R,orig,arc⟩ := five_segment nd vs pf fu ut tv
  rcases orig with rfl|rfl
  · rw [arc] at leg tip ⊢
    exact move_arc sym L R leg tip bypass attach
  · apply Direct.flip
    have lg := List.chain'_reverse.mpr (leg.imp fun _ _ a=>sym _ _ a)
    have tp : IsEnd P.reverse z := by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using tip
    rw [arc] at lg tp ⊢
    exact move_arc sym L R lg tp bypass attach

open private CubicTrap.PentagonFactor.LongTail.open_at_edge from LongTailRingRepair

/-- A reachable tip at the outer end of the omitted far matching edge
suffices for completion, with no condition on the cut or on the side of the
root pentagon containing the tip. -/
theorem outer_tip_repairs (g : Frame α ι e) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {P : List α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x, x∈P ↔ x≠h)
    (unused : ¬Uses P (H.f i) (g.mate (H.f i))) (tip : IsEnd P (g.mate (H.f i))) :
    Direct e P (H.f 0) := by
  have allPorts (j : Fin 5) : H.f j∈P := (span _).mpr (fun eqv=>H.external 0 j (center.trans eqv.symm))
  by_cases ends : IsEnd P (H.f 0)
  · exact ⟨P,.refl _,⟨edges P,0,0,by simp,by simp,by simp,by simp⟩,leg,ends⟩
  have chord : e (H.f i) (g.mate (H.f i))=true := (H.adj i _).mpr (.inr (.inr rfl))
  have forced (j : Fin 5) (nt : ¬IsEnd P (H.f j)) (no : ¬Uses P (H.f j) (g.mate (H.f j))) :
      Uses P (H.f j) (H.f (j-1)) ∧ Uses P (H.f j) (H.f (j+1)) := by
    apply CubicTrap.PentagonFactor.forced_two nd (allPorts j) nt
    intro x use
    rcases (H.adj j _).mp (uses_legal g.symm leg use) with a|b|m
    · exact .inl a
    · exact .inr b
    · exact (no (m ▸ use)).elim
  have atH := forced 0 ends (fun use => (span _).mp (uses_mem_right use) center)
  by_cases endsF : IsEnd P (H.f i)
  · obtain ⟨a,ha⟩ : ∃a,P.head?=some a := Option.isSome_iff_exists.mp (List.isSome_head?.mpr (by
      rintro rfl; cases allPorts 0))
    obtain ⟨b,hb⟩ : ∃b,P.getLast?=some b := ⟨P.getLast (by rintro rfl; cases allPorts 0),List.getLast?_eq_getLast _⟩
    have closed : e a b=true := by
      rcases endsF with l|r <;> rcases tip with j|k
      · exact (H.external i i (Option.some.inj (j.symm.trans l))).elim
      · simpa only [Option.some.inj (ha.symm.trans l),Option.some.inj (hb.symm.trans k)] using chord
      · simpa only [Option.some.inj (ha.symm.trans j),Option.some.inj (hb.symm.trans r)] using g.symm _ _ chord
      · exact (H.external i i (Option.some.inj (k.symm.trans r))).elim
    obtain ⟨Q,pm,⟨common,A,B,old,new,ac,bc⟩,law,hd,_⟩ :=
      CubicTrap.PentagonFactor.LongTail.open_at_edge g.symm ha hb leg closed (.inl atH.1)
    exact ⟨Q,pm,⟨common,A,B,old,new,by omega,by omega⟩,law,.inl hd⟩
  have atF := forced i endsF unused
  rcases far with rfl|rfl
  · exact relocate_arc g.symm nd leg
      (List.Nodup.map H.f.injective (by decide : ([3,2,1,0,4] : List (Fin 5)).Nodup))
      (uses_symm atF.2) atF.1 (uses_symm atH.2) atH.1 tip
      ((H.adj 3 _).mpr (.inr (.inl rfl))) (g.symm _ _ chord)
  · exact relocate_arc g.symm nd leg
      (List.Nodup.map H.f.injective (by decide : ([2,3,4,0,1] : List (Fin 5)).Nodup))
      (uses_symm atF.1) atF.2 (uses_symm atH.1) atH.2 tip
      ((H.adj 2 _).mpr (.inl rfl)) (g.symm _ _ chord)

/-- The criterion on any protected rotation of a labelled path yields a
Hamilton repair in the original full protocol with one budget-two exchange. -/
theorem reached_outer_completes [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {P Q : List α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x, x∈P ↔ x≠h)
    (safe : ¬Uses P (H.f i) (g.mate (H.f i)))
    (run : Reach (withoutEdge e (H.f i) (g.mate (H.f i))) P Q)
    (tip : IsEnd Q (g.mate (H.f i))) : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  have reach := CubicTrap.PentagonFactor.Reach.change_relation run (fun _ _=>withoutEdge_le _ _ _)
  have perm := reach_perm reach
  have unused : ¬Uses Q (H.f i) (g.mate (H.f i)) := by
    have tr := shielded_trace safe run
    cases tr with
    | refl => exact safe
    | tail _ step => exact step.2
  obtain ⟨V,pm,cost,law,ends⟩ := outer_tip_repairs g H center far (perm.nodup_iff.mpr nd)
    (reach_path g.symm leg reach) (fun x=>perm.mem_iff.trans (span x)) unused tip
  exact LongTail.terminal_full G h rep nd span ⟨Q,V,reach,pm,cost,law,_,ends,
    (H.adj 0 _).mpr (.inr (.inr center.symm))⟩

/-- Two ordered chords at a right endpoint expose a specified successor without
an exchange. The first turn leaves the second pivot and its successor in the
unchanged prefix. -/
theorem twice_right (A B C : List α) {v t f p z : α}
    (last : (A++v::t::(B++f::p::C)).getLast?=some z)
    (first : e z f=true) (second : e p v=true) :
    ∃Q, Rotations e 2 (A++v::t::(B++f::p::C)) Q ∧ Q.getLast?=some t := by
  let K := A++v::t::B
  let Q := K++f::(p::C).reverse
  have one : Pivot e (A++v::t::(B++f::p::C)) z f p Q :=
    ⟨last,first,K,C,by simp [K,List.append_assoc],rfl⟩
  let W := B++f::(p::C).reverse
  let S := A++v::(t::W).reverse
  have two : Pivot e Q p v t S := ⟨one.last,second,A,W,by simp [Q,K,W,List.append_assoc],rfl⟩
  exact ⟨S,.right (.right .start one.move) two.move,two.last⟩

/-- The outer pentagon has its middle pair on the prefix, followed by a
terminal three-port run. -/
def cutOrder {m : α → α} (D : Rim e m) (L M : List α) :=
  L++D.f 3::D.f 2::(M++[D.f 4,D.f 0,D.f 1])

def openOrder {m : α → α} (D : Rim e m) (L M : List α) :=
  L++D.f 3::D.f 4::(M.reverse++[D.f 2,D.f 1,D.f 0])

private theorem outer_exchange (g : Frame α ι e) (D : Rim e g.mate) (L M : List α)
    {h : α} (nd : (cutOrder D L M).Nodup) (miss : h∉cutOrder D L M)
    (legal : EdgeChain e (cutOrder D L M)) :
    (cutOrder D L M).Perm (openOrder D L M) ∧
    AtMost 2 (cutOrder D L M) (openOrder D L M) ∧ EdgeChain e (openOrder D L M) := by
  let A := L++[D.f 3]
  let B := D.f 2::(M++[D.f 4])
  let C := [D.f 0,D.f 1]
  have old : A++B++C=cutOrder D L M := by simp [A,B,C,cutOrder,List.append_assoc]
  have newO : A++B.reverse++C.reverse=openOrder D L M := by
    simp [A,B,C,openOrder,List.reverse_append,List.reverse_cons,List.append_assoc]
  have a : A.getLast?=some (D.f 3) := by simp [A]
  have b₀ : B.head?=some (D.f 2) := rfl
  have b₁ : B.getLast?=some (D.f 4) := by
    rw [show B=(D.f 2::M)++[D.f 4] by simp [B], List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have c₀ : C.head?=some (D.f 0) := rfl
  have c₁ : C.getLast?=some (D.f 1) := rfl
  have one : e (D.f 3) (D.f 4)=true := (D.adj 3 _).mpr (.inr (.inl rfl))
  have two : e (D.f 2) (D.f 1)=true := (D.adj 2 _).mpr (.inl rfl)
  have realOld : EdgeChain e (A++B++C) := old ▸ legal
  obtain ⟨pm,cost,_,_⟩ := double_shortcut (E:= fun (_ _:α)=>True) (fun _ _ _=>trivial)
    a b₀ b₁ c₀ c₁ (realOld.imp fun _ _ _=>trivial) (old ▸ miss) (old ▸ nd) trivial trivial trivial
  refine ⟨newO ▸ old ▸ pm,newO ▸ old ▸ cost,newO ▸ ?_⟩
  have parts := List.chain'_append.mp realOld
  have init := List.chain'_append.mp parts.1
  have rb := List.chain'_reverse.mpr (init.2.1.imp fun _ _ ed=>g.symm _ _ ed)
  have rc := List.chain'_reverse.mpr (parts.2.1.imp fun _ _ ed=>g.symm _ _ ed)
  exact PosaExchange.joins (PosaExchange.joins init.1 rb a (by simpa using b₁) one) rc
    (by rw [List.getLast?_append_of_ne_nil _ (by simp [B]),List.getLast?_reverse,b₀])
    (by simpa using c₁) two

/-- A two-edge release of the outer vertex followed by two ordinary right
turns. The prefix keeps its orientation and the intervening strand reverses.
Either order test on the initial path suffices. -/
theorem split_outer_repairs (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (D : Rim e g.mate) (L M : List α)
    {f p v t h : α} (zToF : e (D.f 0) f=true) (pToV : e p v=true) (touch : e t h=true)
    (place : (∃A B C,L=A++v::t::(B++f::p::C)) ∨ (∃A B C,M=A++p::f::(B++t::v::C)))
    (nd : (cutOrder D L M).Nodup) (legal : EdgeChain e (cutOrder D L M))
    (span : ∀x,x∈cutOrder D L M ↔ x≠h) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (cutOrder D L M) := by
  obtain ⟨pm,cost,law⟩ := outer_exchange g D L M nd (fun mem=>(span _).mp mem rfl) legal
  have turns {A B C : List α} (eqv : openOrder D L M=A++v::t::(B++f::p::C)) :
      ∃Q, Rotations e 2 (openOrder D L M) Q ∧ Q.getLast?=some t := by
    have last : (openOrder D L M).getLast?=some (D.f 0) := by
      rw [show openOrder D L M=((L ++ [D.f 3,D.f 4])++M.reverse)++[D.f 2,D.f 1,D.f 0] by
        simp [openOrder,List.append_assoc], List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [eqv] at last ⊢
    exact twice_right A B C last zToF pToV
  have achieved : ∃Q, Rotations e 2 (openOrder D L M) Q ∧ Q.getLast?=some t := by
    rcases place with ⟨A,B,C,eqv⟩|⟨A,B,C,eqv⟩
    · apply turns (A:=A) (B:=B) (C:=C++D.f 3::D.f 4::(M.reverse++[D.f 2,D.f 1,D.f 0]))
      simp [eqv,openOrder,List.append_assoc]
    · apply turns (A:=(L++[D.f 3,D.f 4])++C.reverse) (B:=B.reverse) (C:=A.reverse++[D.f 2,D.f 1,D.f 0])
      simp [eqv,openOrder,List.reverse_append,List.reverse_cons,List.append_assoc]
  obtain ⟨Q,rr,tip⟩ := achieved
  exact TwoExchangeExposure.full G h rep nd span
    ⟨_,_,.start,pm,cost,law,Q,t,rr.reach,.inr tip,touch⟩

end CubicTrap.PentagonFactor.ShieldEndpoint
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.relocate_arc
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.outer_tip_repairs
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.reached_outer_completes
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.split_outer_repairs
