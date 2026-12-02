import ForkSignature

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.physical_switch from MinimumPortForks
variable {p : ℕ}

private theorem choose_inj {r : ZMod p} {S : EndSwitch (frame r)} (ne : S.other≠S.tip) :
    Function.Injective (forkTip S) := by
  intro a b he
  cases a <;> cases b <;> simp_all [forkTip]

private theorem count_fibre {r : ZMod p} {h : Vertex p} {Q : List (Vertex p)}
    {L R : EndSwitch (frame r)} {C : Bool → Bool → List (Vertex p)}
    (nd : Q.Nodup) (leg : EdgeChain (adj r) Q) (sq : ∀v,v∈Q ↔ v≠h)
    (ln : L.other≠L.tip) (rn : R.other≠R.tip)
    (apart : ∀ l b,(forkTip L l).1 ≠ (forkTip R b).1)
    (headQ : Q.head?=some (forkTip L false))
    (corner : ∀ l b, Neutral (frame r) Q (C l b) ∧ (C l b).head?=some (forkTip L l) ∧
       (C l b).getLast?=some (forkTip R b))
    (complete : ∀ T,SignatureOrder r h Q T ↔ ∃l b,T=C l b ∨ T=(C l b).reverse) :
    Nat.card {T : List (Vertex p) // Neutral (frame r) Q T}=4 ∧
    Nat.card {T : List (Vertex p) // SignatureOrder r h Q T}=8 := by
  classical
  let A := {T : List (Vertex p) // Neutral (frame r) Q T}
  let B := {T : List (Vertex p) // SignatureOrder r h Q T}
  let quiet (i : Bool × Bool) : A := ⟨C i.1 i.2,(corner ..).1⟩
  let whole (i : (Bool × Bool) × Bool) : B := if i.2 then
    ⟨(C i.1.1 i.1.2).reverse,(complete _).mpr ⟨_,_,.inr rfl⟩⟩ else
    ⟨C i.1.1 i.1.2,(complete _).mpr ⟨_,_,.inl rfl⟩⟩
  have ci {l b i j} (e : C l b=C i j) : (l,b)=(i,j) := by
    exact Prod.ext (choose_inj ln (Option.some.inj ((corner l b).2.1.symm.trans ((congrArg List.head? e).trans (corner i j).2.1))))
      (choose_inj rn (Option.some.inj ((corner l b).2.2.symm.trans ((congrArg List.getLast? e).trans (corner i j).2.2))))
  have reverseOff (l b i j) : C l b ≠ (C i j).reverse := by
    intro e
    have h1:=congrArg List.head? e
    rw [List.head?_reverse,(corner l b).2.1,(corner i j).2.2] at h1
    exact apart l j (congrArg Prod.fst (Option.some.inj h1))
  have sb : Function.Bijective whole := by
    constructor
    · rintro ⟨⟨l,b⟩,v⟩ ⟨⟨i,j⟩,w⟩ e
      have eqv:=congrArg Subtype.val e
      cases v <;> cases w <;> simp only [whole,Bool.false_eq_true,if_false,if_true] at eqv
      · exact Prod.ext (ci eqv) rfl
      · exact (reverseOff _ _ _ _ eqv).elim
      · exact (reverseOff _ _ _ _ eqv.symm).elim
      · exact Prod.ext (ci (by simpa using congrArg List.reverse eqv)) rfl
    · rintro ⟨T,valid⟩
      obtain ⟨l,b,e|e⟩:=(complete T).mp valid
      · exact ⟨((l,b),false),Subtype.ext (by simpa [whole] using e.symm)⟩
      · exact ⟨((l,b),true),Subtype.ext (by simpa [whole] using e.symm)⟩
  have sa : Function.Bijective quiet := by
    constructor
    · rintro ⟨l,b⟩ ⟨i,j⟩ e; exact ci (congrArg Subtype.val e)
    · rintro ⟨T,neutral⟩
      have pm:=reach_perm neutral.reach
      have sig:=neutral.signature leg
      have completeT : SignatureOrder r h Q T :=
        ⟨pm.nodup_iff.mpr nd,reach_path (frame r).symm leg neutral.reach,fun v=>pm.mem_iff.trans (sq v),sig.1.symm⟩
      obtain ⟨l,b,e|e⟩:=(complete T).mp completeT
      · exact ⟨(l,b),Subtype.ext e.symm⟩
      · have eqv:=sig.2.1
        rw [headQ,e,List.head?_reverse,(corner l b).2.2] at eqv
        exact (apart false b (Option.some.inj eqv)).elim
  have c4:=Nat.card_congr (Equiv.ofBijective quiet sa).symm
  have c8:=Nat.card_congr (Equiv.ofBijective whole sb).symm
  exact ⟨c4.trans (by norm_num [Nat.card_eq_fintype_card]),c8.trans (by norm_num [Nat.card_eq_fintype_card])⟩

theorem fork_cardinality (r : ZMod p) (h : Vertex p) {Q : List (Vertex p)}
    (nd : Q.Nodup) (leg : EdgeChain (adj r) Q) (sq : ∀v,v∈Q ↔ v≠h)
    (L R : EndSwitch (frame r)) (ls : Q=L.cap++L.pivot::L.rest)
    (rs : Q.reverse=R.cap++R.pivot::R.rest) (disjoint : ∃ J,L.rest=J++R.pivot::R.cap.reverse)
    (apart : L.pivot.1≠R.pivot.1) (ln : L.other≠L.tip) (rn : R.other≠R.tip)
    (lf : PortFork r Q L.pivot L.tip L.other) (rf : PortFork r Q R.pivot R.tip R.other) :
    Nat.card {T : List (Vertex p) // Neutral (frame r) Q T}=4 ∧
    Nat.card {T : List (Vertex p) // SignatureOrder r h Q T}=8 := by
  obtain ⟨C,corners,complete⟩:=four_signature_orders r h nd leg sq L R ls rs disjoint apart ln rn lf rf
  have lrow:=(CubicTrap.HaarPentagon.physical_switch r L ls leg).2
  have rrow:=(CubicTrap.HaarPentagon.physical_switch r R rs (List.chain'_reverse.mpr (leg.imp (fun a b k=>(frame r).symm a b k)))).2
  exact count_fibre nd leg sq ln rn (fun l b e=>apart ((lrow l).symm.trans (e.trans (rrow b))))
    (by simp [ls,List.head?_append,L.first,forkTip]) corners complete

/-- A rotation-trapped component has a minimum for which the four quiet
corners exhaust an entire matching signature, up to path reversal. -/
theorem minimum_signature_cardinality [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (h : Vertex p) {P : List (Vertex p)} (nd : P.Nodup) (leg : EdgeChain (adj r) P)
    (span : ∀ v,v∈P ↔ v≠h) (fail : ¬RotationExposure (adj r) P h) :
    ∃ Q, Reach (adj r) P Q ∧ (∀ U, Reach (adj r) Q U → matchCount (mate r) Q≤matchCount (mate r) U) ∧
      Nat.card {T : List (Vertex p) // Neutral (frame r) Q T}=4 ∧
      Nat.card {T : List (Vertex p) // SignatureOrder r h Q T}=8 := by
  obtain ⟨Q,L,R,reach,hm,ls,rs,apart,rn,ln,lf,rf,_,_⟩:=minimum_port_forks r ord h nd leg span fail
  have pm:=reach_perm reach
  have simple:=pm.nodup_iff.mpr nd
  exact ⟨Q,reach,hm,fork_cardinality r h simple (reach_path (frame r).symm leg reach) (fun v=>pm.mem_iff.trans (span v))
    L R ls rs (minimum_switch_intervals simple L R ls rs (fun e=>apart (congrArg Prod.fst e)) hm) apart ln rn lf rf⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.minimum_signature_cardinality
