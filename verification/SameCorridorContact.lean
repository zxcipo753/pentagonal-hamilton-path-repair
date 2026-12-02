import FirstContactObstruction

namespace CubicTrap.PentagonFactor.CrossedContacts.SameCorridor

open Posa PosaExchange Alternating SharpRepair PentEscape MeetingRoutes
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop

variable {α ι : Type} {k e : α → α → Bool}

/-- An interior of a terminal cycle, read from its attachment pole. -/
structure Ends (k : α → α → Bool) (p : α) (A : List α) where
  first : α
  last : α
  front : A.head?=some first
  back : A.getLast?=some last
  distinct : first≠last
  closeFirst : k first p=true
  closeLast : k last p=true

def bell (y b : α) (A I W : List α) := A.reverse ++ y :: (I ++ b :: W)
def ringOrder (A : List α) (flip : Bool) := if flip then A.reverse else A
def endChoice {p : α} {A : List α} (d : Ends k p A) (flip : Bool) :=
  if flip then d.first else d.last

private theorem rev_bell (y b : α) (A I W : List α) :
    (bell y b A I W).reverse=bell b y W I.reverse A := by
  simp [bell,List.reverse_append,List.append_assoc]

private theorem turn_right {y b : α} (A I : List α) {W : List α} (d : Ends k b W) :
    bell y b A I W.reverse ∈ rightMoves k (bell y b A I W) := by
  let K:=A.reverse++y::I
  have shape (T : List α) : bell y b A I T=K++b::T := by simp [bell,K]
  have wn : W≠[] := by rintro rfl; have := d.front; cases this
  have tip : (K++b::W).getLast?=some d.last := by
    rw [show K++b::W=(K++[b])++W by simp,List.getLast?_append_of_ne_nil _ wn,d.back]
  rw [shape,shape,rightMoves,tip]
  exact turnsFrom_iff.mpr ⟨K,b,W,rfl,d.closeLast,rfl⟩

/-- The two terminal cycles can be opened independently. The two ends
of the connector may be consecutive. -/
theorem open_rings {y b : α} {A W : List α} (I : List α) (l : Ends k y A) (r : Ends k b W)
    (left right : Bool) :
    ∃n ≤ 2, Rotations k n (bell y b A I W) (bell y b (ringOrder A left) I (ringOrder W right)) ∧
      (bell y b (ringOrder A left) I (ringOrder W right)).head?=some (endChoice l left) ∧
      (bell y b (ringOrder A left) I (ringOrder W right)).getLast?=some (endChoice r right) := by
  have first : (bell y b A.reverse I W).reverse∈rightMoves k (bell y b A I W).reverse := by
    simpa only [rev_bell] using turn_right (y:=b) W I.reverse l
  have step : Rotations k 1 (bell y b A I W) (bell y b A.reverse I W) := by
    simpa using Rotations.left Rotations.start first
  have path : ∃n≤2, Rotations k n (bell y b A I W) (bell y b (ringOrder A left) I (ringOrder W right)) := by
    cases left <;> cases right
    · exact ⟨0,by decide,.start⟩
    · exact ⟨1,by decide,.right .start (turn_right _ _ r)⟩
    · exact ⟨1,by decide,step⟩
    · exact ⟨2,by decide,.right step (turn_right _ _ r)⟩
  obtain ⟨n,h,run⟩:=path
  refine ⟨n,h,run,?_,?_⟩
  · cases left <;> simp [bell,ringOrder,endChoice,List.head?_append,l.front,l.back]
  · have endT (T : List α) (ne : T≠[]) :
        (bell y b (ringOrder A left) I T).getLast?=T.getLast? := by
      have shape : bell y b (ringOrder A left) I T=
          ((ringOrder A left).reverse++y::(I++[b]))++T := by simp [bell]
      rw [shape,List.getLast?_append_of_ne_nil _ ne]
    cases right
    · exact (endT W (by rintro rfl; have := r.back; cases this)).trans r.back
    · exact (endT W.reverse (by simp; rintro rfl; have := r.back; cases this)).trans
        (by simpa [endChoice] using r.front)

private theorem endpoint_ne {A : List α} {a b : α} (nd : A.Nodup) (size : 2≤A.length)
    (front : A.head?=some a) (back : A.getLast?=some b) : a≠b := by
  cases A with
  | nil => simp at size
  | cons s S =>
    have eqv : s=a := Option.some.inj front
    subst s
    cases S with
    | nil => simp at size
    | cons t T =>
      have bt : (t::T).getLast?=some b := by simpa using back
      intro eqv
      exact (List.nodup_cons.mp nd).1 (eqv ▸ List.mem_of_getLast? bt)

/-- A chord from the last port of the cut corridor to an earlier vertex
of that very corridor creates a barbell with the same physical ordering.
The part before the new pole may be empty. -/
theorem split_same_corridor (sym : ∀a b,k a b=true → k b a=true) (N : Network k)
    (nd : N.start.Nodup) (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j)
    (X A : List α) (y : α) (split : N.S i=X++y::A) (len : 2≤A.length)
    (chord : k (N.ports.last i) y=true) :
    let W:=N.S m++N.c::(N.S j).reverse
    ∃l : Ends k y A, ∃r : Ends k N.b W,
      l.last=N.ports.last i ∧ r.first=N.ports.first m ∧ r.last=N.ports.first j ∧
      ∃n≤3, Rotations k n N.start (bell y N.b A X.reverse W) := by
  let W:=N.S m++N.c::(N.S j).reverse
  have shape : layout N.b N.c N.S i m j = bell y N.b A X.reverse W := by
    simp [layout,bell,W,split,List.reverse_append,List.append_assoc]
  obtain ⟨n,hn,movement⟩:=arrange N.ports i m j im mj ij
  have run:=shape ▸ movement
  have law:=reach_path sym N.legal run.reach
  have clean:=(reach_perm run.reach).nodup_iff.mpr nd
  have pre := List.chain'_append.mp law
  have cleanparts := List.nodup_append.mp clean
  have ne (t : Fin 3) : N.S t≠[] := by intro z; have h:=N.ports.front t; simp [z] at h
  have an : A≠[] := by rintro rfl; simp at len
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp (List.isSome_head?.mpr an)
  have alast : A.getLast?=some (N.ports.last i) := by
    have hs:=N.ports.back i
    rw [split,show X++y::A=(X++[y])++A by simp,List.getLast?_append_of_ne_nil _ an] at hs
    exact hs
  have ay : k a y=true := pre.2.2 a (by simp [ha]) y (by simp)
  let l : Ends k y A := ⟨a,_,ha,alast,endpoint_ne (List.nodup_reverse.mp cleanparts.1) len ha alast,ay,chord⟩
  have wh : W.head?=some (N.ports.first m) := by
    rw [show W=N.S m++N.c::(N.S j).reverse from rfl,List.head?_append_of_ne_nil _ (ne m),N.ports.front m]
  have wt : W.getLast?=some (N.ports.first j) := by
    rw [show W=(N.S m++[N.c])++(N.S j).reverse by simp [W],
      List.getLast?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (ne j))]
    simpa using N.ports.front j
  have nw : W.Nodup := (List.nodup_cons.mp (List.nodup_append.mp
    ((List.nodup_cons.mp cleanparts.2.1).2)).2.1).2
  have lenW : 2≤W.length := by
    have lm:=List.length_pos_iff.mpr (ne m)
    simp [W]; omega
  let r : Ends k N.b W := ⟨_,_,wh,wt,endpoint_ne nw lenW wh wt,N.ports.atFirst m,N.ports.atFirst j⟩
  exact ⟨l,r,rfl,rfl,rfl,n,by split at hn <;> omega,run⟩

private theorem on_rim [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate)
    {p f : α} {A : List α} (s : Fin 5) (pole : p=C.f s)
    (d : Ends (withoutEdge e f (g.mate f)) p A) :
    ∃flip t,endChoice d flip=C.f t := by
  have options (v) (arc : withoutEdge e f (g.mate f) v p=true) :
      (∃t,v=C.f t) ∨ v=g.mate p := by
    have edge:=g.symm _ _ (withoutEdge_le e f (g.mate f) arc)
    rcases (C.adj s v).mp (pole ▸ edge) with a|b|c
    · exact .inl ⟨_,a⟩
    · exact .inl ⟨_,b⟩
    · exact .inr (pole ▸ c)
  rcases options _ d.closeFirst with ⟨t,h⟩|a
  · exact ⟨true,t,h⟩
  rcases options _ d.closeLast with ⟨t,h⟩|b
  · exact ⟨false,t,h⟩
  · exact (d.distinct (a.trans b.symm)).elim

/-- The original and new attachment poles can force a meeting even when
the other theta pole lies outside the target. The budget includes the
preparation of the original corridor layout and both terminal ring turns. -/
theorem same_corridor_meets [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (F : Rim e g.mate) (s t out : Fin 5) (f h : α) (N : Network (withoutEdge e f (g.mate f)))
    (rep : ∀u v,e u v=true ↔ G.Adj u v) (nd : N.start.Nodup)
    (span : ∀u,u∈N.start ↔ u≠h) (cover : ∀v,F.f v∈N.start)
    (sees : e (g.mate (F.f out)) h=true) (safe : ¬Uses N.start f (g.mate f))
    (pole : N.b=F.f s) (i m j : Fin 3) (im : i≠m) (mj : m≠j) (ij : i≠j)
    (X A : List α) (split : N.S i=X++F.f t::A) (len : 2≤A.length)
    (chord : withoutEdge e f (g.mate f) (N.ports.last i) (F.f t)=true) :
    (∃n≤4,∃Q u v,Rotations (withoutEdge e f (g.mate f)) n N.start Q ∧
      Q.head?=some (F.f u) ∧ Q.getLast?=some (F.f v)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 N.start := by
  let k:=withoutEdge e f (g.mate f)
  have sym (a b : α) (eqv : k a b=true) : k b a=true := by
    simp only [k,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at eqv ⊢
    exact ⟨g.symm _ _ eqv.1,fun h=>eqv.2 ((Sym2.eq_swap ..).trans h)⟩
  obtain ⟨l,r,_,_,_,n,hn,built⟩:=split_same_corridor sym N nd i m j im mj ij X A (F.f t) split len chord
  obtain ⟨left,u,hu⟩:=on_rim g F t rfl l
  obtain ⟨right,v,hv⟩:=on_rim g F s pole r
  let W:=N.S m++N.c::(N.S j).reverse
  have prep : ∃n≤3,Rotations k n N.start (bell (F.f t) N.b A X.reverse (ringOrder W right)) := by
    cases right
    · exact ⟨n,hn,built⟩
    · obtain ⟨v,hv,run⟩:=arrange N.ports i j m ij mj.symm im
      have shape : layout N.b N.c N.S i j m=bell (F.f t) N.b A X.reverse W.reverse := by
        simp [layout,bell,W,split,List.reverse_append,List.append_assoc]
      exact ⟨v,by split at hv <;> omega,shape ▸ run⟩
  obtain ⟨a,ha,prepared⟩:=prep
  let chosen:=ringOrder W right
  have finish : ∃b≤1,Rotations k b (bell (F.f t) N.b A X.reverse chosen)
      (bell (F.f t) N.b (ringOrder A left) X.reverse chosen) := by
    cases left
    · exact ⟨0,by decide,.start⟩
    · have rev : (bell (F.f t) N.b A.reverse X.reverse chosen).reverse∈rightMoves k
          (bell (F.f t) N.b A X.reverse chosen).reverse := by
        simpa only [rev_bell] using turn_right (y:=N.b) chosen X.reverse.reverse l
      exact ⟨1,by decide,by simpa using Rotations.left Rotations.start rev⟩
  obtain ⟨b,hb,motion⟩:=finish
  obtain ⟨_,_,_,front,back⟩:=open_rings X.reverse l r left right
  have run:=prepared.trans motion
  rw [hu] at front
  rw [hv] at back
  have tr:=shielded_trace safe run.reach
  exact ⟨⟨a+b,by omega,_,u,v,run,front,back⟩,full_repair_after_meeting G g F rep nd
    (N.legal.imp (fun _ _ ed=>withoutEdge_le _ _ _ ed)) span tr.reach
    (fun u=>(reach_perm tr.reach).mem_iff.mpr (cover u)) front back sees
    (CubicTrap.HaarPentagon.last_guard safe tr)⟩

end CubicTrap.PentagonFactor.CrossedContacts.SameCorridor
#print axioms CubicTrap.PentagonFactor.CrossedContacts.SameCorridor.open_rings
#print axioms CubicTrap.PentagonFactor.CrossedContacts.SameCorridor.split_same_corridor
#print axioms CubicTrap.PentagonFactor.CrossedContacts.SameCorridor.same_corridor_meets
