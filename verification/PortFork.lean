import MinimumEndpointOrders
import HaarHost

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.Alternating.pair_mem from LadderLocal
open private CubicTrap.HaarPentagon.Least CubicTrap.HaarPentagon.minimum_avoids_puncture
  CubicTrap.HaarPentagon.minimum_ends_apart CubicTrap.HaarPentagon.flipLeast
  CubicTrap.HaarPentagon.reverseFailure CubicTrap.HaarPentagon.switch_of_normal from MinimumEndpointOrders
open private CubicTrap.PentagonFactor.PortApproach.turned from TerminalSwitches
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
variable {p : ℕ}

/-- The three matching-edge statuses at a port and its two rim neighbours. -/
def PortFork (r : ZMod p) (P : List (Vertex p)) (a x y : Vertex p) : Prop :=
  Uses P a (mate r a) ∧ ¬Uses P x (mate r x) ∧ ¬Uses P y (mate r y)

theorem portFork_reverse (r : ZMod p) (P : List (Vertex p)) (a x y : Vertex p) :
    PortFork r P.reverse a x y ↔ PortFork r P a x y := by
  simp [PortFork,Uses,reverse_edges]

/-- A used matching edge flanked by two unused matching edges forces one of
the flanking vertices to be an endpoint of every spanning order with these statuses. -/
theorem port_fork_endpoint (r : ZMod p) {P : List (Vertex p)} {a x y : Vertex p}
    (nd : P.Nodup) (leg : EdgeChain (adj r) P) (xy : x≠y)
    (xm : x∈P) (ym : y∈P)
    (ax : adj r a x=true) (ay : adj r a y=true) (nx : mate r a≠x) (ny : mate r a≠y)
    (fork : PortFork r P a x y) : IsEnd P x ∨ IsEnd P y := by
  by_contra! bad
  have rim {z : Vertex p} (inside : z ∈ P) (noEnd : ¬IsEnd P z) (edge : adj r a z=true)
      (nonmatch : mate r a≠z) (absent : ¬Uses P z (mate r z)) : Uses P a z := by
    have restr (u) (used : Uses P z u) : u=up z ∨ u=down z := by
      have choices := (moves r z u).mp (uses_legal (frame r).symm leg used)
      exact choices.resolve_left (fun eqv=>absent (eqv ▸ used))
    obtain ⟨one,two⟩ := CubicTrap.PentagonFactor.forced_two nd inside noEnd restr
    have back := (moves r z a).mp ((frame r).symm _ _ edge)
    rcases back with eqv|eqv|eqv
    · exact (nonmatch ((congrArg (mate r) eqv).trans ((frame r).invol z))).elim
    · exact uses_symm (eqv ▸ one)
    · exact uses_symm (eqv ▸ two)
  have ns := neighbors_of_two nd xy (rim xm bad.1 ax nx fork.2.1) (rim ym bad.2 ay ny fork.2.2) fork.1
  exact ns.elim nx ny

private theorem normal_fork (r : ZMod p) (B : Rim (adj r) (mate r)) {Q A : List (Vertex p)}
    {s : Layout (Gaps (Vertex p))} (nd : Q.Nodup)
    (shape : Q=A++expr B.f (mate r) s) (entry : A.getLast?=some (mate r (B.f s.a)))
    (normal : terminalRimOrder (mask s)=true) :
    PortFork r Q (B.f s.a) (B.f s.z) (B.f s.b) := by
  simp only [terminalRimOrder,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at normal
  have emp (o : Gaps (Vertex p)) (h : o.isSome=false) : o=none := by cases o <;> simp_all
  have u := emp s.u normal.1.1.1
  have v := emp s.v normal.1.1.2
  have x := emp s.x normal.1.2
  have clean : s.a≠s.c := by
    have tr : ∀ a b c : Fin 5, ((b=a+1 ∧ c=b+1) ∨ (b=a-1 ∧ c=b-1)) → a≠c := by decide
    apply tr s.a s.b s.c
    rcases normal.2 with h|h
    · exact .inl h.1.1
    · exact .inr h.1.1
  obtain ⟨A',first⟩ := List.getLast?_eq_some_iff.mp entry
  let M := form B.f (mate r) s.c s.d s.w
  let Z := A'++[mate r (B.f s.a), B.f s.a, B.f s.b, B.f s.c]++M
  have raw : Q=A'++mate r (B.f s.a)::B.f s.a::B.f s.b::B.f s.c::(M++[B.f s.d,B.f s.z]) := by
    simp [shape,first,expr,u,v,x,M,List.append_assoc]
  have final : Q=Z++[B.f s.d,B.f s.z] := by simp [raw,Z,List.append_assoc]
  have pair {l t : List (Vertex p)} {i j : Vertex p} (h : Q=l++i::j::t) : Uses Q i j :=
    h ▸ CubicTrap.Alternating.pair_mem l i j t
  have az := pair raw
  have ab : Uses Q (B.f s.a) (B.f s.b) := pair (t:=B.f s.c::(M++[B.f s.d,B.f s.z])) (l:=A'++[mate r (B.f s.a)]) (by simp [raw])
  have bc : Uses Q (B.f s.b) (B.f s.c) := pair (t:=M++[B.f s.d,B.f s.z]) (l:=A'++[mate r (B.f s.a), B.f s.a]) (by simp [raw])
  have dz := pair final
  have last : Q.getLast?=some (B.f s.z) := by simp [final]
  refine ⟨uses_symm az,?_,?_⟩
  · intro hit
    exact CubicTrap.PentagonFactor.impossible_end nd (B.external _ _) hit (uses_symm dz) (.inr last)
  · intro hit
    have ns := neighbors_of_two nd (fun eqv=>clean (B.f.injective eqv)) (uses_symm ab) bc hit
    exact ns.elim (B.external _ _) (B.external _ _)

private theorem terminal_fork [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {Q : List (Vertex p)} {x z : Vertex p} (nd : Q.Nodup) (leg : EdgeChain (adj r) Q)
    (span : ∀v,v∈Q ↔ v≠h) (fail : ¬RotationExposure (adj r) Q h) (hm : CubicTrap.HaarPentagon.Least r Q)
    (hd : Q.head?=some x) (tl : Q.getLast?=some z) :
    ∃ S : EndSwitch (frame r), Q.reverse=S.cap++S.pivot::S.rest ∧ S.tip=z ∧
      S.pivot.1=z.1 ∧ S.other≠S.tip ∧ PortFork r Q S.pivot S.tip S.other := by
  let B:=ringAt r z
  have off:=CubicTrap.HaarPentagon.minimum_avoids_puncture r h nd leg span fail hm tl
  have distinct:=CubicTrap.HaarPentagon.minimum_ends_apart r ord h nd leg span fail hm hd tl
  have cov (j : Fin 5) : B.f j∈Q := (span _).mpr (fun eqv=>off (show (B.f j).1=h.1 from congrArg Prod.fst eqv))
  have front (j : Fin 5) : Q.head?≠some (B.f j) :=
    fun same=>distinct (show x.1=(B.f j).1 from congrArg Prod.fst (Option.some.inj (hd.symm.trans same)))
  have back : Q.getLast?=some (B.f 0) := (ringAt_zero r z).symm ▸ tl
  rcases terminal_matching_descent (frame r) (simple_ports r ord) B nd leg cov front back with norm|drop
  · obtain ⟨A,s,shape,ent,_,word⟩:=norm
    obtain ⟨S,form,tip,pivot,other,ne⟩:=CubicTrap.HaarPentagon.switch_of_normal r B shape ent word
    have endQ : Q.getLast?=some (B.f s.z) := by
      rw [shape,List.getLast?_append_of_ne_nil _ (by intro eqv; have ht:=expr_last B.f (frame r).mate s; rw [eqv] at ht; cases ht)]
      exact expr_last ..
    exact ⟨S,form,tip.trans (Option.some.inj (endQ.symm.trans tl)),pivot ▸ rfl,ne,
      by rw [pivot,tip,other]; exact normal_fork r B nd shape ent word⟩
  · obtain ⟨_,_,U,step,loss⟩:=drop
    have low:=hm _ step.rotations.reach
    change matchCount (mate r) U+1=matchCount (mate r) Q at loss
    omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.port_fork_endpoint
