import ShieldUsableCycle

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}
open scoped Classical

private theorem shield_lift_missing {A Q : List α} {f : α} (absent : g.mate f∉A)
    (run : Rooted e A Q) : ShieldRoot g f A Q := by
  induction run with
  | refl => exact .refl
  | tail prev step ih => exact ih.tail ⟨step,fun use=>absent
      ((reach_perm (Rooted.reach (prev.tail step))).mem_iff.mp (uses_mem_right use))⟩

private def Hop (g : Frame α ι e) (P T : List α) (u : α) : Prop :=
  ∃Q,Quiet g P Q ∧ Cross g Q T u

private theorem hop_has_two {f : α} {A P : List α} {z : α}
    (nd : A.Nodup) (legal : EdgeChain e A) (long : 2≤A.length) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A P) (last : P.getLast?=some z)
    (off : g.block z≠g.block f) :
    ∃u v, u≠v ∧ (∃T,Hop g P T u) ∧ (∃T,Hop g P T v) := by
  have pm := reach_perm run.ordinary.reach
  have law := reach_path g.symm legal run.ordinary.reach
  rcases two_routes_local g (pm.nodup_iff.mpr nd) law last (pm.length_eq ▸ long) with
    ⟨Q,y,x,quiet,tip,out,adj⟩|⟨u,v,ne,⟨Q,T,q,c⟩,⟨U,V,s,d⟩⟩
  · have rt := run.ordinary.trans quiet.root
    have same := quiet.block g law
    rw [last,tip] at same
    have eqv : s(y,x)=s(f,g.mate f) := Classical.byContradiction (fun diff=>
      stuck ⟨Q,y,x,shield_lift_missing absent rt,tip,fun hx=>out (pm.mem_iff.mpr hx),adj,diff⟩)
    rcases Sym2.eq_iff.mp eqv with one|two
    · exact (off ((Option.some.inj same).trans (congrArg g.block one.1))).elim
    · exact (absent (two.1 ▸ (reach_perm (Rooted.reach rt)).mem_iff.mp (List.mem_of_getLast? tip))).elim
  · exact ⟨u,v,ne,⟨T,Q,q,c⟩,⟨V,U,s,d⟩⟩

private theorem hop_data {P T A : List α} {f z u : α} (absent : g.mate f∉A)
    (law : EdgeChain e A) (run : ShieldRoot g f A P) (tip : P.getLast?=some z) (hop : Hop g P T u) :
    g.block u=g.block z ∧ ShieldRoot g f A T ∧ ∃y,T.getLast?=some y ∧ g.block y=g.block (g.mate u) := by
  obtain ⟨Q,q,c⟩ := hop
  have start := (q.block g (reach_path g.symm law run.ordinary.reach)).trans (cross_blocks c).1
  rw [tip] at start
  refine ⟨(Option.some.inj start).symm,shield_lift_missing absent ((run.ordinary.trans q.root).tail c.move),?_⟩
  have dst := (cross_blocks c).2
  cases h : T.getLast? with
  | none => simp [h] at dst
  | some y => exact ⟨y,rfl,by simpa [h] using dst⟩

private theorem chosen_hop (simple : g.simplePorts) {f : α} {A P : List α} {z : α} {b c : ι}
    (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A P) (tip : P.getLast?=some z)
    (off : g.block z≠g.block f)
    (pair : ∀i∈shieldBlocks g f A,g.quotientGraph.Adj (g.block z) i → i=b ∨ i=c) :
    ∃u T y, Hop g P T u ∧ g.block u=g.block z ∧ g.block (g.mate u)=b ∧
      ShieldRoot g f A T ∧ T.getLast?=some y ∧ g.block y=b := by
  obtain ⟨u,v,ne,⟨T,hu⟩,⟨V,hv⟩⟩ := hop_has_two nd law long absent stuck run tip off
  obtain ⟨su,ru,y,ly,by'⟩ := hop_data absent law run tip hu
  obtain ⟨sv,rv,x,lx,bx⟩ := hop_data absent law run tip hv
  have one := pair _ ⟨T,y,ru,ly,by'⟩ ⟨u,su,rfl⟩
  have two := pair _ ⟨V,x,rv,lx,bx⟩ ⟨v,sv,rfl⟩
  rcases one with dst|dst
  · exact ⟨u,T,y,hu,su,dst,ru,ly,by'.trans dst⟩
  rcases two with tr|tr
  · exact ⟨v,V,x,hv,sv,tr,rv,lx,bx.trans tr⟩
  exact (ne (simple _ _ (su.trans sv.symm) (dst.trans tr.symm))).elim

private theorem mark_mem (g : Frame α ι e) (P : List α) (x : α) :
    s(x,g.mate x)∈matchingEdges g.mate P ↔ Uses P x (g.mate x) := by
  classical
  exact ⟨fun h=>(Multiset.mem_filter.mp h).1,fun h=>Multiset.mem_filter.mpr
    ⟨h,(marked_pair _ g.invol ..).mpr rfl⟩⟩

private theorem hop_mark {P T : List α} {u x : α} (hop : Hop g P T u) :
    (s(x,g.mate x)=s(u,g.mate u) → (Uses T x (g.mate x) ↔ ¬Uses P x (g.mate x))) ∧
    (s(x,g.mate x)≠s(u,g.mate u) → (Uses T x (g.mate x) ↔ Uses P x (g.mate x))) := by
  classical
  obtain ⟨Q,q,c⟩ := hop
  rw [←mark_mem g T,←mark_mem g P,q.signature]
  rcases c.kind with ⟨_,_,_,gain,fresh⟩|⟨_,_,_,gain,fresh⟩
  · rw [gain,Multiset.mem_add,Multiset.mem_singleton]
    exact ⟨fun eqv=>by simp [eqv,fresh],fun ne=>by simp [ne]⟩
  · rw [g.invol,show s(g.mate u,u)=s(u,g.mate u) from Sym2.eq_swap] at gain fresh
    rw [gain,Multiset.mem_add,Multiset.mem_singleton]
    exact ⟨fun eqv=>by simp [eqv,fresh],fun ne=>by simp [ne]⟩

/-- From the same ordering in the neighbouring block, the two arcs of a
square produce incompatible matching signatures upon arrival at the marked
block. Every intermediate ordering is reached by actual rooted rotations. -/
theorem square_route_disagreement (simple : g.simplePorts) {f x : α} {A : List α}
    (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (b : Fin 4 → ι) (inj : Function.Injective b)
    (markedBlock : g.block f=b 0) (start : b 1∈shieldBlocks g f A)
    (pair : ∀j : Fin 4,∀i∈shieldBlocks g f A,g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    (src : g.block x=b 0) (dst : g.block (g.mate x)=b 1) :
    ∃Q Q' z z', ShieldRoot g f A Q ∧ ShieldRoot g f A Q' ∧
      Q.getLast?=some z ∧ Q'.getLast?=some z' ∧ g.block z=b 0 ∧ g.block z'=b 0 ∧
      (Uses Q x (g.mate x) ↔ ¬Uses Q' x (g.mate x)) := by
  obtain ⟨P,z,run,tz,bz⟩ := start
  have step {P : List α} {z : α} {j k l : Fin 4} (run : ShieldRoot g f A P)
      (tip : P.getLast?=some z) (loc : g.block z=b j) (off : j≠0)
      (choose : ∀i,i=b (j-1) ∨ i=b (j+1) → i=b k ∨ i=b l) :
      ∃u T y, Hop g P T u ∧ g.block u=b j ∧ g.block (g.mate u)=b k ∧ ShieldRoot g f A T ∧
        T.getLast?=some y ∧ g.block y=b k := by
    obtain ⟨u,T,y,c,bu,du,rt,lt,bt⟩ := chosen_hop simple nd law long absent stuck run tip
      (fun eqv=>off (inj (loc.symm.trans (eqv.trans markedBlock))))
      (fun i hi ed=>choose i (pair j i hi (loc ▸ ed)))
    exact ⟨u,T,y,c,bu.trans loc,du,rt,lt,bt⟩
  obtain ⟨u,Q,d,hu,bu,du,rq,lq,bd⟩ := step (k:=0) (l:=2) run tz bz (by decide) (fun _ h=>h)
  obtain ⟨v,V,y,hv,bv,dv,rv,lv,by'⟩ := step (k:=2) (l:=0) run tz bz (by decide) (fun _ h=>h.symm)
  obtain ⟨w,W,t,hw,bw,dw,rw',lw,bt⟩ := step (k:=3) (l:=1) rv lv by' (by decide) (fun _ h=>h.symm)
  obtain ⟨a,Q',d',ha,ba,da,rq',lq',bd'⟩ := step (k:=0) (l:=2) rw' lw bt (by decide) (fun _ h=>h.symm)
  have mx : g.mate x=u := simple _ _ (dst.trans bu.symm) (by rw [g.invol,src,du])
  have eqv : s(x,g.mate x)=s(u,g.mate u) := by rw [←mx,g.invol,Sym2.eq_swap]
  have different {a : α} {j k : Fin 4} (s : g.block a=b j) (t : g.block (g.mate a)=b k)
      (di : ¬(j=0 ∧ k=1) ∧ ¬(j=1 ∧ k=0)) : s(x,g.mate x)≠s(a,g.mate a) := by
    rintro he
    rcases Sym2.eq_iff.mp he with aa|aa
    · exact di.1 ⟨inj (s.symm.trans ((congrArg g.block aa.1.symm).trans src)),
        inj (t.symm.trans ((congrArg g.block aa.2.symm).trans dst))⟩
    · exact di.2 ⟨inj (s.symm.trans ((congrArg g.block aa.2.symm).trans dst)),
        inj (t.symm.trans ((congrArg g.block aa.1.symm).trans src))⟩
  exact ⟨Q,Q',d,d',rq,rq',lq,lq',bd,bd',(hop_mark hu).1 eqv |>.trans
    (not_congr (((hop_mark ha).2 (different ba da (by decide))).trans
      (((hop_mark hw).2 (different bw dw (by decide))).trans
       ((hop_mark hv).2 (different bv dv (by decide)))))).symm⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.square_route_disagreement
