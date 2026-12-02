import CrossingInsertion
import RotationProduct
import SwitchNormal

namespace CubicTrap.PentagonFactor.FirstContact
open Posa PosaExchange PentEscape RootMoves Alternating SharpRepair

variable {α ι : Type} {e : α → α → Bool}

/-- After a preparation, the port just before the marked pivot belongs to the
partner block and the partner lies strictly on the transferred side. -/
def OrientedCut (block : α → ι) (w q : α) (U : List α) : Prop :=
  ∃ A B y, U = A ++ q :: B ∧ A.getLast? = some y ∧ block y = block w ∧ w ∈ B

private theorem marked_before [DecidableEq α] (L M N : List α) (a b : α)
    (nd : (L ++ a :: (M ++ b :: N)).Nodup) :
    (L ++ a :: (M ++ b :: N)).idxOf a < (L ++ a :: (M ++ b :: N)).idxOf b := by
  let K := L ++ a :: M
  have shape : L ++ a :: (M ++ b :: N) = K ++ b :: N := by simp [K]
  rw [shape] at nd ⊢
  have inside : a ∈ K := by simp [K]
  have outside : b ∉ K := fun mem => (List.nodup_append.mp nd).2.2 mem (.head _)
  rw [List.idxOf_append_of_mem inside, List.idxOf_append_of_not_mem outside]
  exact lt_of_lt_of_le (List.idxOf_lt_length inside) (Nat.le_add_right _ _)

private theorem before_changed [DecidableEq α] (K S : List α) {w q : α}
    (old : (K ++ S).idxOf w < (K ++ S).idxOf q)
    (new : (K ++ S.reverse).idxOf q < (K ++ S.reverse).idxOf w) : w ∉ K := by
  intro inside
  rw [List.idxOf_append_of_mem inside] at old new
  by_cases qk : q ∈ K
  · rw [List.idxOf_append_of_mem qk] at old new
    omega
  · rw [List.idxOf_append_of_not_mem qk] at new
    have := List.idxOf_lt_length inside
    omega

private theorem prefix_before_mark (K S D T : List α) {w : α}
    (eqv : K ++ S = D ++ w :: T) (off : w ∉ K) :
    ∃ M, D = K ++ M ∧ S = M ++ w :: T := by
  rcases List.append_eq_append_iff.mp eqv with hit|⟨H,k,wt⟩
  · exact hit
  · cases H with
    | nil => exact ⟨[],by simpa using k.symm,by simpa using wt.symm⟩
    | cons b H =>
      have wb : w=b := (List.cons.inj wt).1
      exact (off (by simp [k,wb])).elim

private def donor (D B C : List α) (w q y : α) := D ++ w :: (B ++ q :: y :: C)

private theorem swept {k : α → α → Bool} (D B C : List α) {w q y z p : α}
    (tip : (donor D B C w q y).getLast? = some z) (before : p ∈ D)
    (chord : k z p = true) :
    ∃ A T V, V ∈ rightMoves k (donor D B C w q y) ∧ V = A ++ q :: T ∧
      A.getLast? = some y ∧ w ∈ T := by
  obtain ⟨E,H,rfl⟩ := List.append_of_mem before
  let A := (E ++ p :: C.reverse) ++ [y]
  let T := B.reverse ++ w :: H.reverse
  refine ⟨A,T,A ++ q :: T,?_,rfl,by exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),by simp [T]⟩
  rw [rightMoves,tip]
  apply turnsFrom_iff.mpr
  refine ⟨E,p,H ++ w :: (B ++ q :: y :: C),?_,chord,?_⟩
  · simp [donor]
  · simp [A,T,List.reverse_append,List.append_assoc]

/-- Exact one-turn criterion at a wrong-order external contact. The donor
reads D w B q y C, with partner w before the contacted pivot q. It can
orient the cut by one root-fixed rotation precisely when y belongs to the
partner block and the donor tip has an allowed chord strictly before w. -/
theorem wrong_order_iff [DecidableEq α] (k : α → α → Bool) (block : α → ι)
    (D B C : List α) (w q y z : α) (nd : (D ++ w :: (B ++ q :: y :: C)).Nodup)
    (tip : (D ++ w :: (B ++ q :: y :: C)).getLast? = some z) :
    (∃ V ∈ rightMoves k (D ++ w :: (B ++ q :: y :: C)), OrientedCut block w q V) ↔
      block y = block w ∧ ∃ p ∈ D, k z p = true := by
  let U := donor D B C w q y
  constructor
  · rintro ⟨V,mv,A,T,v,hV,atip,loc,owner⟩
    have old := marked_before D B (y::C) w q nd
    have ndv := (reach_perm (Reach.right (.start : Reach k U U) mv)).nodup_iff.mpr nd
    obtain ⟨B₁,B₂,bt⟩ := List.append_of_mem owner
    have new := marked_before A B₁ B₂ q w (by simpa [hV,bt] using ndv)
    rw [←bt,←hV] at new
    rw [rightMoves,tip] at mv
    obtain ⟨E,p,S,hu,chord,hv⟩ := turnsFrom_iff.mp mv
    let K := E ++ [p]
    have us : D ++ w :: (B ++ q :: y :: C) = K ++ S := by simpa [K] using hu
    have vs : V = K ++ S.reverse := by simpa [K] using hv
    rw [us] at old
    rw [vs] at new
    obtain ⟨M,d,s⟩ := prefix_before_mark K S D _ us.symm (before_changed K S old new)
    let F := (K ++ C.reverse) ++ [y]
    let R := B.reverse ++ w :: M.reverse
    have form : V = F ++ q :: R := by simp [vs,s,F,R,List.reverse_append,List.append_assoc]
    have clean := List.nodup_append.mp (form ▸ ndv)
    have offF : q ∉ F := fun mem => clean.2.2 mem (.head _)
    have offR : q ∉ R := (List.nodup_cons.mp clean.2.1).1
    have fa := ((List.append_cons_inj_of_not_mem offF offR).mp (form.symm.trans hV)).1
    have vy : y=v := by simpa [←fa,F] using atip
    exact ⟨vy ▸ loc,p,by simp [d,K],chord⟩
  · rintro ⟨loc,p,mem,chord⟩
    obtain ⟨A,T,V,mv,form,tipA,wt⟩ := swept D B C tip mem chord
    exact ⟨V,mv,A,T,y,form,tipA,loc,wt⟩

/-- At an attained contact keep the receiving endpoint fixed throughout the
preparation. A single switch to the donor to reverse the marked interval,
followed by the physical transfer and one exchange, exposes the seam. -/
theorem wrong_order_contact_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (D B C R : List α) {P : List α} {x u q y z t f h : α}
    (rep : ∀a b, e a b=true ↔ G.Adj a b) (nd : P.Nodup) (lg : EdgeChain e P)
    (span : ∀a, a∈P ↔ a≠h) (sees : e x h=true)
    (arrived : Reach e P ((D ++ g.mate u :: (B ++ q :: y :: C)).reverse ++ x :: R))
    (safe : ¬Uses ((D ++ g.mate u :: (B ++ q :: y :: C)).reverse ++ x :: R) f (g.mate f))
    (head : (D ++ g.mate u :: (B ++ q :: y :: C)).head?=some u)
    (tip : (D ++ g.mate u :: (B ++ q :: y :: C)).getLast?=some t)
    (last : R.getLast?=some z) (contact : withoutEdge e f (g.mate f) z q=true)
    (loc : g.block y=g.block (g.mate u))
    (early : ∃p∈D, withoutEdge e f (g.mate f) t p=true)
    (distinct : s(f,g.mate f)≠s(u,g.mate u)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  let U := donor D B C (g.mate u) q y
  let k := withoutEdge e f (g.mate f)
  have clean := List.nodup_append.mp ((reach_perm arrived).nodup_iff.mpr nd)
  obtain ⟨V,mv,A,T,v,form,ta,place,own⟩ := (wrong_order_iff k g.block D B C
    (g.mate u) q y t (List.nodup_reverse.mp clean.1) tip).mpr ⟨loc,early⟩
  have prepare : Rooted k U (A ++ q :: T) := .tail .refl (form ▸ mv)
  have an : A ≠ [] := by rintro rfl; cases ta
  have ah : A.head?=some u := by
    simpa only [List.head?_append_of_ne_nil _ an] using prepare.head.trans head
  have avail : R.head?≠some (g.mate u) := by
    intro rh
    have old : g.mate u ∈ U := by simp [U,donor]
    exact clean.2.2 (List.mem_reverse.mpr old)
      (.tail x (List.mem_of_mem_head? (by simp [rh])))
  exact transfer_completes G g U R A T R rep nd lg span sees arrived safe ah ta place
    (.tail q own) prepare .refl last avail contact distinct

open private CubicTrap.PentagonFactor.split_right from RotationProduct

/-- Before the first suffix-to-prefix chord every rooted donor rotation is
already a rooted rotation on the suffix. -/
private theorem frozen (k : α → α → Bool) (K S : List α) (ne : S ≠ [])
    (quiet : AvoidsPrefix k S K) {V : List α} (run : Rooted k (K++S) V) :
    ∃ Y, Rooted k S Y ∧ V=K++Y := by
  induction run with
  | refl => exact ⟨S,.refl,rfl⟩
  | tail _ mv ih =>
    obtain ⟨Y,ry,rfl⟩ := ih
    have yn : Y≠[] := by
      intro h
      have equ := (reach_perm ry.reach).length_eq
      exact ne (List.length_eq_zero_iff.mp (by simpa [h] using equ.symm))
    obtain ⟨T,mv',rfl⟩ := CubicTrap.PentagonFactor.split_right yn mv
      (fun z last p mem => quiet Y z ry last p mem)
    exact ⟨T,ry.tail mv',rfl⟩

private theorem fixed_neighbour (k : α → α → Bool) (sym : ∀a b,k a b=true → k b a=true)
    {q y : α} (C : List α) (legal : EdgeChain k (q::y::C))
    (unique : ∀v∈q::y::C, k q v=true → v=y) {Y : List α} (ry : Rooted k (q::y::C) Y) :
    ∃T,Y=q::y::T := by
  have perm := reach_perm ry.reach
  have len := perm.length_eq
  cases Y with
  | nil => simp at len
  | cons a Y =>
    cases Y with
    | nil => simp at len
    | cons b T =>
      have aq : a=q := Option.some.inj ry.head
      subst a
      have ed := (reach_path sym legal ry.reach).rel_head
      have eqv := unique b (perm.mem_iff.mp (List.Mem.tail _ (.head _))) ed
      exact ⟨T,by rw [eqv]⟩

/-- For an adjacent wrong-order contact D w q y C, all preparatory
rotations at the donor end reduce to the shorter rooted suffix q y C.
Its root q has a single neighbour there, forcing the next vertex y.
An exit is a chord from a reachable suffix tip into D or to w. -/
theorem adjacent_contact_iff [DecidableEq α] (k : α → α → Bool) (block : α → ι)
    (D C : List α) (w q y : α) (nd : (D++w::q::y::C).Nodup)
    (sym : ∀a b,k a b=true → k b a=true) (legal : EdgeChain k (q::y::C))
    (unique : ∀v∈q::y::C, k q v=true → v=y) (loc : block y=block w) :
    (∃V, Rooted k (D++w::q::y::C) V ∧
      (V.getLast?=some q ∨ OrientedCut block w q V)) ↔
    ∃Y t, Rooted k (q::y::C) Y ∧ Y.getLast?=some t ∧ ∃p∈D++[w], k t p=true := by
  let K := D++[w]
  let S := q::y::C
  have uform : D++w::q::y::C = K++S := by simp [K,S]
  constructor
  · rintro ⟨V,rv,hV⟩
    by_contra no
    have quiet : AvoidsPrefix k S K := by
      intro Y t ry last p mem
      cases h : k t p with
      | false => rfl
      | true => exact (no ⟨Y,t,ry,last,p,mem,h⟩).elim
    obtain ⟨Y,ry,eqv⟩ := frozen k K S (List.cons_ne_nil _ _) quiet (uform ▸ rv)
    obtain ⟨T,rfl⟩ := fixed_neighbour k sym C legal unique ry
    have form : V=D++w::q::y::T := by simpa [K] using eqv
    have ndv := (reach_perm rv.reach).nodup_iff.mpr nd
    rcases hV with last|⟨A,B,v,split,_,_,owner⟩
    · rw [form,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at last
      have ny : (y::T).getLast?=some q := by
        simpa only [List.getLast?_cons_cons] using last
      have nS := (List.nodup_cons.mp (List.nodup_append.mp (form ▸ ndv)).2.1).2
      exact (List.nodup_cons.mp nS).1 (List.mem_of_getLast? ny)
    · obtain ⟨H,J,bs⟩ := List.append_of_mem owner
      have wrong := marked_before D [] (y::T) w q (form ▸ ndv)
      have ready := marked_before A H J q w (by simpa [split,bs] using ndv)
      simp only [List.nil_append,←form] at wrong
      rw [←bs,←split] at ready
      omega
  · rintro ⟨Y,t,ry,last,p,mem,chord⟩
    obtain ⟨T,rfl⟩ := fixed_neighbour k sym C legal unique ry
    have prep : Rooted k (D++w::q::y::C) (D++w::q::y::T) := by
      simpa [K,S] using rooted_prefix K ry
    have nt := (reach_perm prep.reach).nodup_iff.mpr nd
    have tt : (D++w::q::y::T).getLast?=some t := by
      simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast?_cons_cons] using last
    rcases List.mem_append.mp mem with d|a
    · obtain ⟨V,mv,ok⟩ := (wrong_order_iff k block D [] T w q y t nt tt).mpr ⟨loc,p,d,chord⟩
      exact ⟨V,prep.tail mv,.inr ok⟩
    · have hp : p=w := List.mem_singleton.mp a
      subst p
      let V := D++w::(q::y::T).reverse
      have mv : V∈rightMoves k (D++w::q::y::T) := by
        rw [rightMoves,tt]
        exact turnsFrom_iff.mpr ⟨D,w,q::y::T,rfl,chord,rfl⟩
      have vform : V=(D++w::(y::T).reverse)++[q] := by simp [V]
      exact ⟨V,prep.tail mv,.inl (vform ▸ List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _))⟩

open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget

/-- For a matching contact q--mate(q) into the held tip, cubicity supplies
the degree-one suffix root required by the reduction. Every exit from this
shorter suffix into the earlier donor prefix repairs the original labelled
path, either by closing its ends or by transferring the root partner. -/
theorem adjacent_matching_contact_repairs [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (D C R : List α) {P : List α} {x u q y f h : α}
    (rep : ∀a b,e a b=true ↔ G.Adj a b) (nd : P.Nodup) (lg : EdgeChain e P)
    (span : ∀a,a∈P ↔ a≠h) (sees : e x h=true)
    (arrived : Reach e P ((D++g.mate u::q::y::C).reverse++x::R))
    (safe : ¬Uses ((D++g.mate u::q::y::C).reverse++x::R) f (g.mate f))
    (head : (D++g.mate u::q::y::C).head?=some u)
    (last : R.getLast?=some (g.mate q))
    (contact : withoutEdge e f (g.mate f) (g.mate q) q=true)
    (distinct : s(f,g.mate f)≠s(u,g.mate u))
    (exit : ∃Y t, Rooted (withoutEdge e f (g.mate f)) (q::y::C) Y ∧ Y.getLast?=some t ∧
      ∃p∈D++[g.mate u], withoutEdge e f (g.mate f) t p=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  let w := g.mate u
  let z := g.mate q
  let U := D++w::q::y::C
  let k := withoutEdge e f (g.mate f)
  have sym (a b : α) (h : k a b=true) : k b a=true := by
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨g.symm _ _ h.1,fun eqv=>h.2 ((Sym2.eq_swap ..).trans eqv)⟩
  have clean := List.nodup_append.mp ((reach_perm arrived).nodup_iff.mpr nd)
  have du : U.Nodup := List.nodup_reverse.mp clean.1
  have duw := List.nodup_cons.mp (List.nodup_append.mp du).2.1
  have dzy : z∉U := fun m=>clean.2.2 (List.mem_reverse.mpr m) (.tail x (List.mem_of_getLast? last))
  have notZ {v : α} (h : v∈w::q::y::C) : v≠z := fun eqv=>dzy (eqv ▸ List.mem_append_right D h)
  have leg0 := CubicTrap.PentagonFactor.guarded_chain _ _ (reach_path g.symm lg arrived) safe
  have lu : EdgeChain k U :=
    (List.chain'_reverse.mp (List.chain'_append.mp leg0).1).imp (fun _ _ ed=>sym _ _ ed)
  have law := (List.chain'_append.mp lu).2.1
  have qw := withoutEdge_le e f (g.mate f) (sym _ _ law.rel_head)
  have qy := withoutEdge_le e f (g.mate f) law.tail.rel_head
  have loc : g.block y=g.block w :=
    (((g.adj q y).mp qy).resolve_left (notZ (by simp))).1.symm.trans
      (((g.adj q w).mp qw).resolve_left (notZ (by simp))).1
  have single (v) (m : v∈q::y::C) (chord : k q v=true) : v=y := by
    rcases CubicTrap.SwitchGeometry.frame_subcubic g q w y z v qw qy
      (g.symm _ _ (withoutEdge_le e f (g.mate f) contact)) (withoutEdge_le e f (g.mate f) chord)
      with wy|wz|wv|yz|yv|zv
    · exact (duw.1 (wy ▸ (by simp : y∈q::y::C))).elim
    · exact (notZ (.head _) wz).elim
    · exact (duw.1 (wv ▸ m)).elim
    · exact (notZ (.tail _ (.tail _ (.head _))) yz).elim
    · exact yv.symm
    · exact (notZ (.tail _ m) zv.symm).elim
  obtain ⟨V,rv,sol⟩ := (adjacent_contact_iff k g.block D C w q y du sym law.tail single loc).mpr exit
  rcases sol with done|⟨A,B,v,vshape,atip,place,own⟩
  · have lift : Reach k (U.reverse++x::R) (V.reverse++x::R) := by
      simpa using join_rooted_arms U [x] R V R rv (.refl : Rooted k R R)
    have full := tailReach arrived (shielded_trace safe lift).reach
    have rn : R≠[] := by rintro rfl; cases last
    have vn : V.reverse≠[] := by intro hz; simp_all
    have fh : (V.reverse++x::R).head?=some q := by simpa [List.head?_append_of_ne_nil _ vn] using done
    have lt : (V.reverse++x::R).getLast?=some z := by
      rw [show V.reverse++x::R=(V.reverse++[x])++R by simp,List.getLast?_append_of_ne_nil _ rn,last]
    obtain ⟨T,n,_,rot,ends⟩ := closed_expose_bounded (reach_path sym leg0 lift) fh lt contact
      (show x∈V.reverse++x::R by simp)
    have done := tailReach full (CubicTrap.PentagonFactor.Reach.change_relation rot.reach (fun _ _=>withoutEdge_le _ _ _))
    exact TwoExchangeExposure.full G h rep nd span
      ⟨T,T,done,.refl _,⟨edges T,0,0,by simp,by simp,by simp,by simp⟩,
        reach_path g.symm lg done,T,x,.start,ends,sees⟩
  · subst V
    have an : A≠[] := by rintro rfl; cases atip
    have ah : A.head?=some u := by simpa only [List.head?_append_of_ne_nil _ an] using rv.head.trans head
    have other : R.head?≠some w := by
      intro rh
      exact clean.2.2 (List.mem_reverse.mpr (show w∈U by simp [U]))
        (.tail x (List.mem_of_mem_head? (by simp [rh])))
    exact transfer_completes G g U R A B R rep nd lg span sees arrived safe ah atip place
      (.tail q own) rv .refl last other contact distinct

end CubicTrap.PentagonFactor.FirstContact
#print axioms CubicTrap.PentagonFactor.FirstContact.wrong_order_iff
#print axioms CubicTrap.PentagonFactor.FirstContact.wrong_order_contact_repairs
#print axioms CubicTrap.PentagonFactor.FirstContact.adjacent_contact_iff
#print axioms CubicTrap.PentagonFactor.FirstContact.adjacent_matching_contact_repairs
