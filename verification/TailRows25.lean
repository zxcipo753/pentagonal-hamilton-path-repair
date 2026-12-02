import FullPortRow
import Physical25

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ}

structure TailRows (r : ZMod p) (D : Rim (adj r) (mate r)) (L : List (Vertex p)) (Ftip : Vertex p) where
  v : Fin 26 → Block p
  d : Fin 26 → Fin 5
  Y : Fin 26 → List (Vertex p)
  vi : Function.Injective v
  first : v 0=(D.f 4).1
  last : v 25=Ftip.1
  colour : d 25=Ftip.2
  read : (List.ofFn Y).flatten=D.f 4::L
  step : ∀t,cross r (v t) (d t)=v (t+1)
  visited : ∀t,t≠0 → v t∈blockTrace (frame r) L
  onto : ∀b∈blockTrace (frame r) L,∃t,v t=b
  order : ∀t,t≠0 → (∀k : Fin 5,(v t,k)∈L) →
    (d t=d (t-1)+1 ∨ d (t-1)=d t+1) ∧
      Y t=(List.finRange 5).map (fun k=>(v t,d (t-1)+k*(d (t-1)-d t)))
  ends : ∀t,t≠0 → (Y t).head?=some (v t,d (t-1)) ∧ (Y t).getLast?=some (v t,d t)
  lasts : ∀t,(Y t).getLast?=some (v t,d t)
  nonempty : ∀t,Y t≠[]
  internal : ∀t,t≠0 → t≠25 → s(v t,v (t+1))∈edges (blockTrace (frame r) L)

private theorem forward_edge {α : Type} (q : List α) (k : Nat) (h : k+1<q.length) :
    s(q[k],q[k+1])∈edges q := by
  induction q generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => simp [edges]
      | succ j => exact Multiset.mem_add.mpr (.inr (ih j (by simpa using h)))

/-- Index the physical rows of a strict tail without changing the initial
root or the order of its vertices. The colours come from actual transitions. -/
theorem build_tail_rows (r : ZMod p) (D : Rim (adj r) (mate r)) (L : List (Vertex p)) (Ftip : Vertex p)
    (seam : mate r Ftip=D.f 2) (last : L.getLast?=some Ftip)
    (leg : EdgeChain (adj r) (D.f 2::D.f 3::D.f 4::L)) (nd : L.Nodup)
    (unique : (blockTrace (frame r) L).Nodup) (length : (blockTrace (frame r) L).length=25)
    (outside : (D.f 4).1∉blockTrace (frame r) L) (same2 : (D.f 2).1=(D.f 4).1)
    (same3 : (D.f 3).1=(D.f 4).1) : Nonempty (TailRows r D L Ftip) := by
  classical
  let g:=frame r
  let q:=blockTrace g L
  let C:List (Block p):=(D.f 4).1::q
  change q.length=25 at length
  have len : C.length=26 := by simp [C,length]
  have ndC : C.Nodup := List.nodup_cons.mpr ⟨outside,unique⟩
  let v (t : Fin 26) := C[t.val]'(by rw [len]; exact t.isLt)
  have vc : List.ofFn v=C := List.ext_get (by simp [len]) (by intro j h k; simp only [List.get_ofFn]; rfl)
  have vi : Function.Injective v := by
    intro a b eqv
    have eqIdx := ndC.get_inj_iff.mp (show C.get ⟨a.val,by omega⟩=C.get ⟨b.val,by omega⟩ from eqv)
    exact Fin.ext (congrArg (fun u : Fin C.length=>u.val) eqIdx)
  have first : v 0=(D.f 4).1 := rfl
  have visited (t : Fin 26) (pos : t≠0) : v t∈q := by
    have a : t.val≠0 := fun h=>pos (Fin.ext h)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero a
    simp [v,C,hu,List.getElem_mem]
  have onto (b) (mem : b∈q) : ∃t,v t=b := by
    apply List.mem_ofFn.mp
    rw [vc]
    exact .tail _ mem
  let piece (b : Block p) := if b=(D.f 4).1 then [D.f 2,D.f 3,D.f 4] else chunk g L b
  let cut (b : Block p) := if b=(D.f 4).1 then [D.f 4] else chunk g L b
  let X (t : Fin 26) := piece (v t)
  let Y (t : Fin 26) := cut (v t)
  have apart {t : Fin 26} (h : t≠0) : v t≠(D.f 4).1 := fun he=>h (vi (he.trans first.symm))
  have xc (t : Fin 26) (h : t≠0) : X t=chunk g L (v t) := if_neg (apart h)
  have yc (t : Fin 26) (h : t≠0) : Y t=chunk g L (v t) := if_neg (apart h)
  have flat (B : List (Vertex p)) :
      (List.ofFn (fun t=>if v t=(D.f 4).1 then B else chunk g L (v t))).flatten=B++L := by
    have mp := List.map_ofFn (f:=v) (g:=fun a=>if a=(D.f 4).1 then B else chunk g L a)
    rw [show List.ofFn (fun t=>if v t=(D.f 4).1 then B else chunk g L (v t))=(List.ofFn v).map (fun a=>if a=(D.f 4).1 then B else chunk g L a) from mp.symm, vc]
    change ((if (D.f 4).1=(D.f 4).1 then B else _)::q.map _).flatten=B++L
    simp only [if_true,List.flatten_cons]
    congr 1
    calc
      _ = q.flatMap (chunk g L) := by
        rw [List.flatMap_def]
        congr 1
        apply List.map_congr_left
        intro x hx
        have ne : x≠(D.f 4).1 := fun eqv=>outside (eqv ▸ hx)
        simp [ne]
      _ = L := flatten_trace g L unique
  have eqX : (List.ofFn X).flatten=D.f 2::D.f 3::D.f 4::L := flat _
  have eqY : (List.ofFn Y).flatten=D.f 4::L := flat _
  have inh (t) : X t≠[] := by
    by_cases pos : t=0
    · subst t
      simp [X,piece,first]
    · obtain ⟨u,mem,atU⟩ := (blockTrace_visits g _ _).mp (visited t pos)
      intro empty
      exact (List.not_mem_nil (a:=u)) (empty ▸ (xc t pos ▸ (mem_chunk g).mpr ⟨mem,atU⟩))
  have row (t) (a) (mem : a∈X t) : a.1=v t := by
    by_cases pos : t=0
    · subst t
      simp [X,piece,first] at mem
      rcases mem with rfl|rfl|rfl <;> first | exact same2 | exact same3 | rfl
    · exact ((mem_chunk g).mp (xc t pos ▸ mem)).2
  have lastX : (X 25).getLast?=some Ftip := by
    have allLast := congrArg List.getLast? eqX
    have nil : L≠[] := by rintro rfl; simp at last
    have fullLast : ((List.ofFn X).flatten).getLast?=some Ftip := by
      rw [eqX]
      cases L <;> simp_all
    have form : List.ofFn X = (List.ofFn (fun j : Fin 25=>X j.castSucc))++[X 25] := List.ofFn_succ' X
    rw [form,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.getLast?_append_of_ne_nil _ (inh 25)] at fullLast
    exact fullLast
  have lastV := (row 25 Ftip (List.mem_of_getLast? lastX)).symm
  have zeroX : X 0=[D.f 2,D.f 3,D.f 4] := by simp [X,piece,first]
  obtain ⟨d,step,ends,starts,laws⟩ := physical_cycle_ports r v vi X inh row (eqX.symm ▸ leg) (by
    intro x hx y hy
    rw [lastX] at hx
    rw [zeroX] at hy
    obtain rfl := Option.some.inj hx.symm
    obtain rfl := Option.some.inj hy.symm
    exact ((frame r).adj _ _).mpr (.inl seam.symm))
  have colour := congrArg Prod.snd (Option.some.inj ((ends 25).symm.trans lastX))
  have st (t) : (X t).head?=some (v t,d (t-1)) := by simpa only [sub_add_cancel] using starts (t-1)
  refine ⟨⟨v,d,Y,vi,first,lastV,colour,eqY,step,visited,onto,?_,?_,?_,?_,?_⟩⟩
  · intro t pos allPorts
    have eqRows := (xc t pos).trans (yc t pos).symm
    rw [←eqRows]
    apply full_port_row r (v t) (X t) (by rw [xc t pos]; exact nd.filter _) (laws _) (row _)
      (fun k=>xc t pos ▸ (mem_chunk g).mpr ⟨allPorts k,rfl⟩) (st t) (ends t)
  · intro t pos
    rw [yc t pos,←xc t pos]
    exact ⟨st t,ends t⟩
  · intro t
    by_cases pos : t=0
    · subst t
      have original := ends 0
      rw [zeroX] at original
      simpa [Y,cut,first] using original
    · rw [yc t pos,←xc t pos]
      exact ends t
  · intro t
    by_cases pos : t=0
    · subst t
      simp [Y,cut,first]
    · rw [yc t pos,←xc t pos]
      exact inh t
  · intro t lo hi
    have bound := t.isLt
    have small : t.val<25 := (by decide : ∀t : Fin 26,t≠25 → t.val<25) t hi
    have next : (t+1).val=t.val+1 := Fin.val_add_one_of_lt small
    have positive : 0<t.val := Nat.pos_of_ne_zero (fun n=>lo (Fin.ext n))
    obtain ⟨k,eqk⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have first' : v t=q[k]'(by omega) := by simp [v,C,eqk]
    have last' : v (t+1)=q[k+1]'(by omega) := by simp [v,C,next,eqk]
    rw [first',last']
    exact forward_edge q k _

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.build_tail_rows
