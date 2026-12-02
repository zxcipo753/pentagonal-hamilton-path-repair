import MeetingExtract
namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.MeetingRoutes.split_all
 CubicTrap.PentagonFactor.MeetingRoutes.normalize from MeetingExtract
open private CubicTrap.Alternating.split_uses from LadderDegree
variable {α ι : Type} {e : α → α → Bool}

theorem model (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {i j t : Port}
    (nd : P.Nodup) (leg : EdgeChain e P) (cover : ∀k,C.f k∈P)
    (head : P.head?=some (C.f i)) (last : P.getLast?=some (C.f j))
    (used : Uses P (C.f t) (g.mate (C.f t))) :
    ∃s : Layout (Gaps α), P=expr C.f g.mate s ∧ Input (mask s) ∧ crossing (mask s) t=true := by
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
  refine ⟨s,by simp [s,expr,su,sv,sw,sx,List.append_assoc],?_,?_⟩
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
  · have memt : t∈[a,b,c,d,z] := by
      have all : ([a,b,c,d,z].toFinset : Finset Port)=Finset.univ := Finset.eq_univ_of_card _ (by
        rw [List.toFinset_card_of_nodup (by simpa [List.nodup_cons,List.mem_cons] using uniq)];rfl)
      exact List.mem_toFinset.mp (all ▸ Finset.mem_univ t)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at memt
    rcases memt with ht|ht|ht|ht|ht <;> subst t
    · apply Classical.byContradiction
      intro hh
      have no : crossing (mask s) a=false := Bool.eq_false_iff.mpr hh
      have absentu : ou₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentu] at su
      have sh : [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]=([])++C.f a::(u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]) := by simp [List.append_assoc]
      rw [sh,CubicTrap.Alternating.split_uses _ _ _ _ (sh ▸ nd)] at used
      rcases used with bad|bad
      · simp at bad
      · have contra : C.f b=g.mate (C.f a) := by simpa only [su,form_none,List.append_nil,List.nil_append,List.getLast?_concat,List.getLast?_singleton,List.head?_cons,Option.some.injEq,List.cons_append,List.head?_append] using bad
        exact C.external a b contra.symm
    · apply Classical.byContradiction
      intro hh
      have no : crossing (mask s) b=false := Bool.eq_false_iff.mpr hh
      have absentu : ou₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentu] at su
      have absentv : ov₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentv] at sv
      have sh : [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]=([C.f a] ++ u)++C.f b::(v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]) := by simp [List.append_assoc]
      rw [sh,CubicTrap.Alternating.split_uses _ _ _ _ (sh ▸ nd)] at used
      rcases used with bad|bad
      · have contra : C.f a=g.mate (C.f b) := by
          rw [su,form_none,List.append_nil] at bad
          exact Option.some.inj bad
        exact C.external b a contra.symm
      · have contra : C.f c=g.mate (C.f b) := by simpa only [sv,form_none,List.append_nil,List.nil_append,List.getLast?_concat,List.getLast?_singleton,List.head?_cons,Option.some.injEq,List.cons_append,List.head?_append] using bad
        exact C.external b c contra.symm
    · apply Classical.byContradiction
      intro hh
      have no : crossing (mask s) c=false := Bool.eq_false_iff.mpr hh
      have absentv : ov₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentv] at sv
      have absentw : ow₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentw] at sw
      have sh : [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]=([C.f a] ++ u ++ [C.f b] ++ v)++C.f c::(w ++ [C.f d] ++ x ++ [C.f z]) := by simp [List.append_assoc]
      rw [sh,CubicTrap.Alternating.split_uses _ _ _ _ (sh ▸ nd)] at used
      rcases used with bad|bad
      · have contra : C.f b=g.mate (C.f c) := by
          rw [sv,form_none,List.append_nil] at bad
          rw [List.getLast?_append_of_ne_nil _ (by simp : [C.f b]≠[])] at bad
          exact Option.some.inj bad
        exact C.external c b contra.symm
      · have contra : C.f d=g.mate (C.f c) := by simpa only [sw,form_none,List.append_nil,List.nil_append,List.getLast?_concat,List.getLast?_singleton,List.head?_cons,Option.some.injEq,List.cons_append,List.head?_append] using bad
        exact C.external c d contra.symm
    · apply Classical.byContradiction
      intro hh
      have no : crossing (mask s) d=false := Bool.eq_false_iff.mpr hh
      have absentw : ow₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentw] at sw
      have absentx : ox₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentx] at sx
      have sh : [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]=([C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w)++C.f d::(x ++ [C.f z]) := by simp [List.append_assoc]
      rw [sh,CubicTrap.Alternating.split_uses _ _ _ _ (sh ▸ nd)] at used
      rcases used with bad|bad
      · have contra : C.f c=g.mate (C.f d) := by
          rw [sw,form_none,List.append_nil] at bad
          rw [List.getLast?_append_of_ne_nil _ (by simp : [C.f c]≠[])] at bad
          exact Option.some.inj bad
        exact C.external d c contra.symm
      · have contra : C.f z=g.mate (C.f d) := by simpa only [sx,form_none,List.append_nil,List.nil_append,List.getLast?_concat,List.getLast?_singleton,List.head?_cons,Option.some.injEq,List.cons_append,List.head?_append] using bad
        exact C.external d z contra.symm
    · apply Classical.byContradiction
      intro hh
      have no : crossing (mask s) z=false := Bool.eq_false_iff.mpr hh
      have absentx : ox₁=none := by
        apply Classical.byContradiction
        intro ne
        have yes := Option.isSome_iff_ne_none.mpr ne
        simp [crossing,mask,s,Layout.map,yes] at no
      rw [absentx] at sx
      have sh : [C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x ++ [C.f z]=([C.f a] ++ u ++ [C.f b] ++ v ++ [C.f c] ++ w ++ [C.f d] ++ x)++C.f z::([]) := by simp [List.append_assoc]
      rw [sh,CubicTrap.Alternating.split_uses _ _ _ _ (sh ▸ nd)] at used
      rcases used with bad|bad
      · have contra : C.f d=g.mate (C.f z) := by
          rw [sx,form_none,List.append_nil] at bad
          rw [List.getLast?_append_of_ne_nil _ (by simp : [C.f d]≠[])] at bad
          exact Option.some.inj bad
        exact C.external z d contra.symm
      · simp at bad
end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.model
