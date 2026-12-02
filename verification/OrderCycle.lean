import SaturatedAccess
namespace CubicTrap.PentagonFactor.SaturatedRouting
open scoped List
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- Port words with the fixed saturated tip numbered zero. Even steps
reverse the first rim edge; the other cycle edges reverse both. -/
def portWord : Fin 8 → List Port := ![
  [1,2,3,4,0], [2,1,3,4,0], [4,3,1,2,0], [3,4,1,2,0],
  [2,1,4,3,0], [1,2,4,3,0], [3,4,2,1,0], [4,3,2,1,0]]
def mayExit (i : Fin 8) (t : Port) : Bool :=
  match portWord i with
  | [k,a,b,c,z] => exitMask k (a,b) (c,z) t
  | _ => false

noncomputable def portTag {m : α→α} (C : Rim e m) (v : α) : Option Port :=
  open Classical in if h : ∃j, C.f j=v then some h.choose else none

private theorem tagged_eq {m : α→α} (C : Rim e m) (v : α) (i : Port) :
    portTag C v=some i ↔ C.f i=v := by
  classical
  unfold portTag
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun eqv => eqv ▸ h.choose_spec,fun eqv => C.f.injective (h.choose_spec.trans eqv.symm)⟩
  · simp only [reduceCtorEq,false_iff]; exact fun eqv => h ⟨_,eqv⟩

noncomputable def portOrder {m : α→α} (C : Rim e m) (P : List α) := P.filterMap (portTag C)

private theorem short_order {m : α→α} (C : Rim e m) {P : List α} (nd : P.Nodup) :
    (portOrder C P).length≤5 := by
  classical
  have distinct : (portOrder C P).Nodup := nd.filterMap (fun a b t ha hb =>
    ((tagged_eq C a t).mp ha).symm.trans ((tagged_eq C b t).mp hb))
  simpa [List.toFinset_card_of_nodup distinct] using Finset.card_le_univ (portOrder C P).toFinset

private theorem ends_sub {L : List α} {x y : α} (A : List α)
    (form : L=[x]++A++[y]) : [x,y]<+L := by
  subst L
  simp

theorem pairing_projection (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    {k a b c z : Port} (nd : P.Nodup) (shape : HasPairing g C P k a b c z) :
    portOrder C P=[k,a,b,c,z] := by
  obtain ⟨A,X,Y,head,rfl⟩ := shape
  obtain ⟨L,rfl⟩ := List.getLast?_eq_some_iff.mp head
  have x : [C.f a,C.f b]<+excursion g.mate (C.f a) X (C.f b) := by
    exact ends_sub (g.mate (C.f a)::(X++[g.mate (C.f b)])) (by simp [excursion,List.append_assoc])
  have y : [C.f c,C.f z]<+excursion g.mate (C.f c) Y (C.f z) := by
    exact ends_sub (g.mate (C.f c)::(Y++[g.mate (C.f z)])) (by simp [excursion,List.append_assoc])
  have startSub : [C.f k]<+(L++[C.f k]) := List.sublist_append_right ..
  have keep := ((startSub.append x).append y).filterMap (portTag C)
  have tag (j : Port) : portTag C (C.f j)=some j := (tagged_eq ..).mpr rfl
  have contained : [k,a,b,c,z]<+portOrder C (path C (L++[C.f k]) ⟨(a,b),X⟩ ⟨(c,z),Y⟩) := by
    simpa [portOrder,path,Strand.verts,tag,List.append_assoc] using keep
  exact (contained.eq_of_length_le (short_order C nd)).symm

private theorem index_of_order : ∀k a b c : Port, [k,a,b,c,0].Nodup →
    (a=k-1 ∨ a=k+1) → (c=b-1 ∨ c=b+1) → ∃i,portWord i=[k,a,b,c,0] := by decide

theorem saturated_index (g : Frame α ι e) (C : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (C.f 0))
    (sat : ∀j,Uses P (C.f j) (g.mate (C.f j))) :
    ∃i, portOrder C P=portWord i ∧
      ∀t, mayExit i t=true → MateAccess g P (C.f t) := by
  obtain ⟨k,a,b,c,A,X,Y,uniq,ab,bc,hd,shape⟩ := saturated_strands_of_last g C nd lg tip sat
  obtain ⟨i,word⟩ := index_of_order k a b c uniq ab bc
  have pf : HasPairing g C P k a b c 0 := ⟨A,X,Y,hd,shape⟩
  refine ⟨i,(pairing_projection g C nd pf).trans word.symm,?_⟩
  obtain ⟨kk,aa,bb,cc,_,pf',_,out,_⟩ := saturated_exposures g C nd lg tip sat
  have unique := (pairing_projection g C nd pf).symm.trans (pairing_projection g C nd pf')
  simp only [List.cons.injEq,and_true,true_and] at unique
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique
  simpa only [mayExit,word] using out

/-- An opposite-end turn reverses a prefix of the projected port word. -/
theorem opposite_prefix {m : α→α} (C : Rim e m) {P Q : List α}
    (move : Q.reverse∈rightMoves e P.reverse) :
    ∃n≤(portOrder C P).length, portOrder C Q =
      ((portOrder C P).take n).reverse ++ (portOrder C P).drop n := by
  cases h : P.reverse.getLast? with
  | none => simp [rightMoves,h] at move
  | some z =>
    rw [rightMoves,h] at move
    obtain ⟨L,x,T,hp,_,hq⟩ := turnsFrom_iff.mp move
    have p : P=T.reverse++(x::L.reverse) := by
      simpa [List.append_assoc] using congrArg List.reverse hp
    have q : Q=T++(x::L.reverse) := by
      simpa [List.append_assoc] using congrArg List.reverse hq
    subst P; subst Q
    refine ⟨(T.reverse.filterMap (portTag C)).length,?_,?_⟩
    · simp [portOrder]
    · simp only [portOrder,List.filterMap_append,List.take_left,List.drop_left,
        List.filterMap_reverse,List.reverse_reverse]

def nearPhase (i j : Fin 8) : Prop := j=i ∨ j=i+1 ∨ j=i-1
instance (i j : Fin 8) : Decidable (nearPhase i j) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem prefix_table : ∀i j : Fin 8, ∀n : Fin 6,
    portWord j = ((portWord i).take n).reverse ++ (portWord i).drop n → nearPhase i j := by decide

theorem opposite_phase {m : α→α} (C : Rim e m) {P Q : List α} {i j : Fin 8}
    (move : Q.reverse∈rightMoves e P.reverse) (hp : portOrder C P=portWord i)
    (hq : portOrder C Q=portWord j) : nearPhase i j := by
  obtain ⟨n,bound,eqn⟩ := opposite_prefix C move
  rw [hp] at bound eqn
  have five : ∀i : Fin 8,(portWord i).length=5 := by decide
  rw [five] at bound
  exact prefix_table i j ⟨n,by omega⟩ (hq.symm.trans eqn)

private def badAlong (i j : Fin 8) (t : Port) (sign : Bool) (n : Nat) : Bool :=
  let next := fun k : Nat => if sign then i+(k:Fin 8) else i-(k:Fin 8)
  next n == j && (List.range (n+1)).all (fun k => !mayExit (next k) t)

/-- The component of the initial phase after deleting target-enabling phases. -/
def badInterval (i : Fin 8) (t : Port) : Finset (Fin 8) := Finset.univ.filter fun j =>
  (List.range 4).any (fun n => badAlong i j t true n || badAlong i j t false n)

def badBound (t : Port) : Nat := if t=2 ∨ t=3 then 3 else 2

private theorem interval_start : ∀i t, mayExit i t=false → i∈badInterval i t := by decide
private theorem interval_closed : ∀i j k t, j∈badInterval i t → nearPhase j k →
    mayExit k t=false → k∈badInterval i t := by decide
theorem interval_size : ∀i t,(badInterval i t).card≤badBound t := by decide
theorem exit_frequency : ∀t, (Finset.univ.filter (fun j : Fin 8 => mayExit j t)).card=4 := by decide

/-- Each step moves the opposite end and retains the five matching edges.
The guard may impose further requirements, including a protected far edge. -/
def OppositeRun (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop) :=
  Relation.ReflTransGen (fun P Q : List α => Q.reverse∈rightMoves e P.reverse ∧
    (∀j, Uses Q (C.f j) (g.mate (C.f j))) ∧ G Q)

private theorem run_move {g : Frame α ι e} {C : Rim e g.mate} {G : List α → Prop}
    {P Q : List α} (r : OppositeRun g C G P Q) :
    Posa.Reach e P Q ∧ Q.getLast?=P.getLast? := by
  induction r with
  | refl => exact ⟨.start,rfl⟩
  | tail _ step ih =>
    have eqh := (right_change step.1).1
    refine ⟨by simpa using Posa.Reach.left ih.1 step.1,?_⟩
    simpa using eqh.symm.trans (by simpa using ih.2)

theorem opposite_exit_or_interval (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop)
    {P : List α} {i : Fin 8} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (C.f 0)) (sat : ∀j, Uses P (C.f j) (g.mate (C.f j)))
    (start : portOrder C P=portWord i) (t : Port) :
    (∃Q j, OppositeRun g C G P Q ∧ portOrder C Q=portWord j ∧
      mayExit j t=true ∧ MateAccess g Q (C.f t)) ∨
    (∀Q, OppositeRun g C G P Q → ∃j∈badInterval i t, portOrder C Q=portWord j) := by
  classical
  by_cases ok : ∃Q j, OppositeRun g C G P Q ∧ portOrder C Q=portWord j ∧
      mayExit j t=true ∧ MateAccess g Q (C.f t)
  · exact .inl ok
  right
  intro Q run
  have proj {T} (r : OppositeRun g C G P T)
      (full : ∀j, Uses T (C.f j) (g.mate (C.f j))) :
      ∃j, portOrder C T=portWord j ∧ ∀t,mayExit j t=true → MateAccess g T (C.f t) := by
    obtain ⟨moves,last⟩ := run_move r
    exact saturated_index g C ((reach_perm moves).nodup_iff.mpr nd)
      (reach_path g.symm lg moves) (last.trans tip) full
  have inj : Function.Injective portWord := by decide
  induction run with
  | refl =>
    obtain ⟨j,w,access⟩ := proj .refl sat
    have eqv := inj (w.symm.trans start)
    subst j
    have no : mayExit i t=false := by
      cases val : mayExit i t with
      | false => rfl
      | true => exact False.elim (ok ⟨P,i,.refl,start,val,access t val⟩)
    exact ⟨i,interval_start i t no,start⟩
  | @tail T U r step ih =>
    obtain ⟨j,mem,word⟩ := ih
    obtain ⟨k,w,access⟩ := proj (.tail r step) step.2.1
    have no : mayExit k t=false := by
      cases val : mayExit k t with
      | false => rfl
      | true => exact False.elim (ok ⟨U,k,.tail r step,w,val,access t val⟩)
    exact ⟨k,interval_closed i j k t mem (opposite_phase C step.1 word w) no,w⟩

/-- The physical orbit needs at most four distinct port orders to certify a
specified matching exit. For the tip and its two rim neighbours, three suffice. -/
theorem exit_of_phase_count (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop)
    {P : List α} {i : Fin 8} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (C.f 0)) (sat : ∀j, Uses P (C.f j) (g.mate (C.f j)))
    (start : portOrder C P=portWord i) (t : Port) (witnesses : Finset (Fin 8))
    (reached : ∀j∈witnesses, ∃Q, OppositeRun g C G P Q ∧ portOrder C Q=portWord j)
    (size : badBound t<witnesses.card) :
    ∃Q j, OppositeRun g C G P Q ∧ portOrder C Q=portWord j ∧
      mayExit j t=true ∧ MateAccess g Q (C.f t) := by
  rcases opposite_exit_or_interval g C G nd lg tip sat start t with yes|small
  · exact yes
  · have sub : witnesses ⊆ badInterval i t := by
      intro j hj
      obtain ⟨Q,run,ord⟩ := reached j hj
      obtain ⟨k,hk,w⟩ := small Q run
      have inj : Function.Injective portWord := by decide
      exact inj (w.symm.trans ord) ▸ hk
    exact False.elim ((Nat.not_le_of_lt size) ((Finset.card_le_card sub).trans (interval_size i t)))

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.saturated_index
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.opposite_exit_or_interval
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.exit_of_phase_count
