import ApproachTable
import MeetingRepair
namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.MeetingRoutes.split_all
  CubicTrap.PentagonFactor.MeetingRoutes.split_next
  CubicTrap.PentagonFactor.MeetingRoutes.five_word
  CubicTrap.PentagonFactor.MeetingRoutes.normalize from MeetingExtract
variable {α ι : Type} {e : α → α → Bool}

private theorem suffix_model (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {i j : Port}
    (nd : P.Nodup) (leg : EdgeChain e P) (cover : ∀k,C.f k∈P)
    (head : P.head?=some (C.f i)) (last : P.getLast?=some (C.f j)) :
    ∃s : Layout (Gaps α), P=expr C.f g.mate s ∧ Input (mask s) := by
  obtain ⟨⟨a,b,c,d,z,u,v,w,x⟩,shape,uniq,ou,ov,ow,ox⟩ :=
    CubicTrap.PentagonFactor.MeetingRoutes.split_all C nd cover head last
  change P=[C.f a]++u++[C.f b]++v++[C.f c]++w++[C.f d]++x++[C.f z] at shape
  subst P
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at uniq
  obtain ⟨ou₁,su,oku⟩ := CubicTrap.PentagonFactor.MeetingRoutes.normalize g C (i:=a) (j:=b) (by tauto) u ou (leg.infix (show [C.f a]++u++[C.f b] <:+: _ from ⟨[],v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z],by simp [List.append_assoc]⟩))
  obtain ⟨ov₁,sv,okv⟩ := CubicTrap.PentagonFactor.MeetingRoutes.normalize g C (i:=b) (j:=c) (by tauto) v ov (leg.infix (show [C.f b]++v++[C.f c] <:+: _ from ⟨[C.f a] ++ u,w ++ [C.f d] ++ x ++ [C.f z],by simp [List.append_assoc]⟩))
  obtain ⟨ow₁,sw,okw⟩ := CubicTrap.PentagonFactor.MeetingRoutes.normalize g C (i:=c) (j:=d) (by tauto) w ow (leg.infix (show [C.f c]++w++[C.f d] <:+: _ from ⟨[C.f a] ++ u ++ [C.f b] ++ v,x ++ [C.f z],by simp [List.append_assoc]⟩))
  obtain ⟨ox₁,sx,okx⟩ := CubicTrap.PentagonFactor.MeetingRoutes.normalize g C (i:=d) (j:=z) (by tauto) x ox (leg.infix (show [C.f d]++x++[C.f z] <:+: _ from ⟨[C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w,[],by simp [List.append_assoc]⟩))
  let s : Layout (Gaps α) := ⟨a,b,c,d,z,ou₁,ov₁,ow₁,ox₁⟩
  refine ⟨s,by simp [s,expr,su,sv,sw,sx,List.append_assoc],?_⟩
  · refine ⟨by simpa [s,mask,Layout.map,List.nodup_cons,List.mem_cons] using uniq,oku,okv,okw,okx,?_,?_,?_⟩
    · change (!(ou₁.isSome && ov₁.isSome))=true
      cases oh : ou₁ with
      | none => simp
      | some Z =>
        cases ohh : ov₁ with
        | none => simp
        | some W =>
          rw [oh] at su; rw [ohh] at sv
          have repeated : [g.mate (C.f b),C.f b,g.mate (C.f b)] <:+: _ :=
            (show _ <:+: [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z] from ⟨[C.f a] ++ [g.mate (C.f a)] ++ Z,W ++ [g.mate (C.f c)] ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z],by simp [su,sv,List.append_assoc]⟩)
          have bad := nd.sublist repeated.sublist
          simp at bad
    · change (!(ov₁.isSome && ow₁.isSome))=true
      cases oh : ov₁ with
      | none => simp
      | some Z =>
        cases ohh : ow₁ with
        | none => simp
        | some W =>
          rw [oh] at sv; rw [ohh] at sw
          have repeated : [g.mate (C.f c),C.f c,g.mate (C.f c)] <:+: _ :=
            (show _ <:+: [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z] from ⟨[C.f a] ++ u ++ [C.f b] ++ [g.mate (C.f b)] ++ Z,W ++ [g.mate (C.f d)] ++ [C.f d] ++ x ++ [C.f z],by simp [sv,sw,List.append_assoc]⟩)
          have bad := nd.sublist repeated.sublist
          simp at bad
    · change (!(ow₁.isSome && ox₁.isSome))=true
      cases oh : ow₁ with
      | none => simp
      | some Z =>
        cases ohh : ox₁ with
        | none => simp
        | some W =>
          rw [oh] at sw; rw [ohh] at sx
          have repeated : [g.mate (C.f d),C.f d,g.mate (C.f d)] <:+: _ :=
            (show _ <:+: [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z] from ⟨[C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ [g.mate (C.f c)] ++ Z,W ++ [g.mate (C.f z)] ++ [C.f z],by simp [sw,sx,List.append_assoc]⟩)
          have bad := nd.sublist repeated.sublist
          simp at bad
/-- Every ordering with its moving end in an intact pentagon and its fixed end
outside it admits the anchored port signature used by the approach test. -/
theorem read_approach (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {i : Port}
    (nd : P.Nodup) (leg : EdgeChain e P) (cover : ∀j,B.f j∈P)
    (front : ∀j,P.head?≠some (B.f j)) (back : P.getLast?=some (B.f i)) :
    ∃A s, P=A++expr B.f g.mate s ∧ Input (mask s) ∧ (mask s).u=false ∧
      A.getLast?=some (g.mate (B.f s.a)) ∧ (∀j,B.f j∉A) := by
  obtain ⟨a,b,c,d,z,order,_⟩ := CubicTrap.PentagonFactor.MeetingRoutes.five_word B nd cover
  obtain ⟨A,R,shape,off,_⟩ := CubicTrap.PentagonFactor.MeetingRoutes.split_next B P order
  have ndR := (shape ▸ nd).of_append_right
  have legR := (List.chain'_append.mp (shape ▸ leg)).2.1
  have inR (j) : B.f j∈ B.f a::R := by
    rcases List.mem_append.mp (shape ▸ cover j) with bad|hit
    · exact (off _ bad j rfl).elim
    · exact hit
  have tip : (B.f a :: R).getLast?=some (B.f i) := by
    rw [shape,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at back
    exact back
  obtain ⟨s,word,good⟩ := suffix_model g B ndR legR inR rfl tip
  have prep : P=A++expr B.f g.mate s := by rw [shape,word]
  have nonempty : A≠[] := by rintro rfl; exact front a (by simp [shape])
  have existsLast : ∃y,A.getLast?=some y := by
    cases hz : A.getLast? with
    | none => exact (nonempty (by simpa using hz)).elim
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,hy⟩ := existsLast
  obtain ⟨L,pa⟩ := List.getLast?_eq_some_iff.mp hy
  have ah : some (B.f a)=(expr B.f g.mate s).head? := by rw [←word]; rfl
  have aa : a=s.a := B.f.injective (Option.some.inj (ah.trans (expr_head ..)))
  have yx : y=g.mate (B.f s.a) := by
    have used : e y (B.f a)=true :=
      (List.chain'_append_cons_cons.mp (show EdgeChain e (L++y::B.f a::R) by
        simpa [shape,pa,List.append_assoc] using leg)).2.1
    rcases (B.adj a y).mp (g.symm _ _ used) with n|n|n
    · exact (off y (List.mem_of_getLast? hy) _ n).elim
    · exact (off y (List.mem_of_getLast? hy) _ n).elim
    · rwa [←aa]
  have gap : s.u=none := by
    cases gap : s.u with
    | none => rfl
    | some E =>
      let V := form B.f g.mate s.b s.c s.v ++ [B.f s.c] ++
        form B.f g.mate s.c s.d s.w ++ [B.f s.d] ++ form B.f g.mate s.d s.z s.x ++ [B.f s.z]
      have repeatv : [y,B.f s.a,y] <:+: P := ⟨L,E++[g.mate (B.f s.b),B.f s.b]++V,by
        simp [prep,pa,expr,gap,yx,V,List.append_assoc]⟩
      have bad := nd.sublist repeatv.sublist
      simp at bad
  exact ⟨A,s,prep,good,by simp [mask,Layout.map,gap],yx ▸ hy,fun j h=>off _ h j rfl⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.read_approach
