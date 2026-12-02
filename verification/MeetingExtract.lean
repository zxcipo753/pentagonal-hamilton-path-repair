import MeetingRoutes
namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape SaturatedRouting
open private CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq
  CubicTrap.PentagonFactor.SaturatedRouting.short_order from OrderCycle
variable {α ι : Type} {e : α → α → Bool} {m : α → α}
private abbrev outside (C : Rim e m) (L : List α) := ∀v∈L, ∀i, v≠C.f i
private theorem split_next (C : Rim e m) (P : List α) {i : Port} {w : List Port}
    (h : P.filterMap (portTag C) = i::w) :
    ∃L R, P=L++C.f i::R ∧ outside C L ∧ R.filterMap (portTag C)=w := by
  induction P with
  | nil => simp at h
  | cons x P ih =>
    cases hx : portTag C x with
    | none =>
      simp [List.filterMap_cons,hx] at h
      obtain ⟨L,R,rfl,off,tail⟩ := ih h
      refine ⟨x::L,R,rfl,?_,tail⟩
      intro v hv j
      rcases List.mem_cons.mp hv with rfl|hv
      · intro s; have tag := (CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C v j).mpr s.symm
        simp [hx] at tag
      · exact off _ hv _
    | some j =>
      simp [List.filterMap_cons,hx] at h
      obtain ⟨rfl,h⟩ := h
      exact ⟨[],P,by simp [(CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C x _).mp hx],by simp [outside],h⟩

private theorem five_word (C : Rim e m) {P : List α} (nd : P.Nodup) (cover : ∀i,C.f i∈P) :
    ∃a b c d z, portOrder C P=[a,b,c,d,z] ∧ [a,b,c,d,z].Nodup := by
  classical
  have all : (portOrder C P).toFinset=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨C.f i,cover i,
      (CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C _ _).mpr rfl⟩)
  have h := List.toFinset_card_le (portOrder C P)
  rw [all] at h
  change 5≤_ at h
  have size := CubicTrap.PentagonFactor.SaturatedRouting.short_order C nd
  have ndd : (portOrder C P).Nodup := nd.filterMap (fun x y t hx hy =>
    ((CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C x t).mp hx).symm.trans
    ((CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C y t).mp hy))
  generalize order : portOrder C P=l at h size ndd ⊢
  obtain _|⟨a,l⟩ := l <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
  obtain _|⟨b,l⟩ := l <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
  obtain _|⟨c,l⟩ := l <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
  obtain _|⟨d,l⟩ := l <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
  obtain _|⟨z,l⟩ := l <;> simp_all only [List.length_nil,List.length_cons] <;> try omega
  have le : l.length=0 := by omega
  obtain rfl := List.eq_nil_of_length_eq_zero le
  exact ⟨_,_,_,_,_,rfl,ndd⟩

def raw (C : Rim e m) (s : Layout (List α)) : List α :=
  [C.f s.a] ++ s.u ++ [C.f s.b] ++ s.v ++ [C.f s.c] ++ s.w ++
  [C.f s.d] ++ s.x ++ [C.f s.z]

private theorem split_all (C : Rim e m) {P : List α} {i j : Port} (nd : P.Nodup)
    (cover : ∀k,C.f k∈P) (head : P.head?=some (C.f i)) (last : P.getLast?=some (C.f j)) :
    ∃s : Layout (List α), P=raw C s ∧ [s.a,s.b,s.c,s.d,s.z].Nodup ∧
      outside C s.u ∧ outside C s.v ∧ outside C s.w ∧ outside C s.x := by
  obtain ⟨a,b,c,d,z,word,distinct⟩ := five_word C nd cover
  obtain ⟨A0,P1,h0,off0,w1⟩ := split_next C _ word
  obtain ⟨A1,P2,h1,off1,w2⟩ := split_next C _ w1
  obtain ⟨A2,P3,h2,off2,w3⟩ := split_next C _ w2
  obtain ⟨A3,P4,h3,off3,w4⟩ := split_next C _ w3
  obtain ⟨A4,P5,h4,off4,w5⟩ := split_next C _ w4
  have tail0 : P5=[] := by
    by_contra nz
    have shape : P=(A0++[C.f a]++A1++[C.f b]++A2++[C.f c]++A3++[C.f d]++A4++[C.f z])++P5 := by
      simp [h0,h1,h2,h3,h4,List.append_assoc]
    rw [shape,List.getLast?_append_of_ne_nil _ nz] at last
    have noTag := List.filterMap_eq_nil_iff.mp w5 (C.f j) (List.mem_of_getLast? last)
    have yesTag := (CubicTrap.PentagonFactor.SaturatedRouting.tagged_eq C (C.f j) j).mpr rfl
    simp [noTag] at yesTag
  obtain rfl := tail0
  have front0 : A0=[] := by
    cases A0 with
    | nil => rfl
    | cons v L =>
      rw [h0] at head
      simp at head
      exact (off0 v (by simp) i head).elim
  obtain rfl := front0
  refine ⟨⟨a,b,c,d,z,A1,A2,A3,A4⟩,?_,distinct,off1,off2,off3,off4⟩
  simp [h0,h1,h2,h3,h4,raw,List.append_assoc]

private theorem edge_infix {P : List α} (lg : EdgeChain e P) {x y : α}
    (inf : [x,y] <:+: P) : e x y=true := by
  obtain ⟨A,B,rfl⟩ := inf
  exact (List.chain'_append_cons_cons.mp (show EdgeChain e (A++x::y::B) by simpa using lg)).2.1

private theorem normalize (g : Frame α ι e) (C : Rim e g.mate) {i j : Port} (diff : i≠j)
    (G : List α) (off : outside C G) (lg : EdgeChain e ([C.f i]++G++[C.f j])) :
    ∃o : Gaps α, G=form C.f g.mate i j o ∧ (o.isSome || StrandRoutes.near i j)=true := by
  have which {k : Port} {v : α} (out : ∀r,v≠C.f r) (ad : e (C.f k) v=true) :
      v=g.mate (C.f k) := by
    rcases (C.adj k v).mp ad with h|h|h
    · exact (out _ h).elim
    · exact (out _ h).elim
    · exact h
  cases G with
  | nil =>
    have ed := edge_infix lg (show [C.f i,C.f j] <:+: _ from ⟨[],[],rfl⟩)
    refine ⟨none,rfl,?_⟩
    simp only [Option.isSome_none,Bool.false_or,StrandRoutes.near,decide_eq_true_eq]
    rcases (C.adj i _).mp ed with h|h|h
    · exact .inr (C.f.injective h)
    · exact .inl (C.f.injective h)
    · exact (C.external i j h.symm).elim
  | cons y Y =>
    have ed := edge_infix lg (show [C.f i,y] <:+: _ from ⟨[],Y++[C.f j],rfl⟩)
    have l := which (off y (by simp)) ed
    rcases List.eq_nil_or_concat Y with rfl|⟨M,z,rfl⟩
    · have ed' := edge_infix lg (show [y,C.f j] <:+: _ from ⟨[C.f i],[],rfl⟩)
      have r := which (off y (by simp)) (g.symm _ _ ed')
      exact (diff (C.f.injective (g.invol.injective (l.symm.trans r)))).elim
    · have ed' := edge_infix lg (show [z,C.f j] <:+: _ from
        ⟨C.f i::y::M,[],by simp [List.concat_eq_append,List.append_assoc]⟩)
      have r := which (off z (by simp [List.concat_eq_append])) (g.symm _ _ ed')
      refine ⟨some M,?_,by simp⟩
      simp [List.concat_eq_append,l,r,form]
end CubicTrap.PentagonFactor.MeetingRoutes
