import FixedEndPaletteDescent
namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.ShieldPort.four_run CubicTrap.PentagonFactor.ShieldPort.expose_left from FourPortOrientation
open private CubicTrap.PentagonFactor.split_right from RotationProduct
open private CubicTrap.Alternating.first_uses from LadderDegree

private theorem restore {r : ZMod 11} {P Q : List (Vertex 11)} {h : Vertex 11}
    (rr : Reach (adj r) P Q) (repair : HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 Q) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  obtain ⟨A,B,earlier,pm,cost,law,done⟩ := repair
  have run : Reach (HoleSubdivision.HoleGraph.edge (graph r)) P Q :=
    CubicTrap.PentagonFactor.Reach.change_relation rr (fun _ _ a=>by simpa only [HoleSubdivision.HoleGraph.edge,decide_eq_true_eq] using a)
  exact ⟨A,B,tailReach run earlier,pm,cost,law,done⟩

private theorem close_at {r : ZMod 11} {Q : List (Vertex 11)} {a b h : Vertex 11}
    (nd : Q.Nodup) (law : EdgeChain (adj r) Q) (span : ∀x,x∈Q ↔ x≠h)
    (hd : Q.head?=some a) (last : Q.getLast?=some b) (edge : adj r b a=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 Q := by
  let x := mate r h
  have present : x∈Q := (span x).mpr (by
    intro same; have bad := (frame r).outside h
    exact bad (congrArg (frame r).block same))
  obtain ⟨U,n,_,run,tip⟩ := closed_expose_bounded law hd last edge present
  exact eleven_endpoint_repair r h nd law span run tip
    ((frame r).symm _ _ (((frame r).adj ..).mpr (.inl rfl)))

/-- At a terminal order of an arbitrary two-ended preparation, a missing
shield is enough if port 0 is the current left tip and its edge to 4 is absent.
The preparation itself may temporarily insert the shield. -/
theorem eleven_terminal_palette_descent (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    {P Q : List (Vertex 11)} (pre : Reach (adj r) P Q)
    (nd : Q.Nodup) (law : EdgeChain (adj r) Q) (span : ∀x,x∈Q ↔ x≠h)
    (in2 : D.f 2∈Q) (in4 : D.f 4∈Q) (head : Q.head?=some (D.f 0))
    (safe : ¬Uses Q (H.f i) (mate r (H.f i))) (free : ¬Uses Q (D.f 0) (D.f 4))
    (c : Fin 5) (missing : ∀x : Vertex 11,x.2=c → ¬Uses Q x (mate r x)) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  apply restore pre
  let g := frame r
  let f := H.f i
  let k := withoutEdge (adj r) f (mate r f)
  have finish {U : List (Vertex 11)} (run : Reach k Q U) (end2 : IsEnd U (D.f 2)) :=
    ShieldEndpoint.reached_outer_completes (graph r) g (fun _ _=>Iff.rfl) H center far nd law span safe run (by change IsEnd U (mate r (H.f i)); rw [outer]; exact end2)
  by_cases two : IsEnd Q (D.f 2)
  · exact finish .start two
  by_cases four : IsEnd Q (D.f 4)
  · rcases four with h4|t4
    · exact ((show (0 : Fin 5)≠4 by decide) (D.f.injective (Option.some.inj (head.symm.trans h4)))).elim
    · exact close_at nd law span head t4 ((D.adj ..).mpr (.inr (.inl rfl)))
  have sides := CubicTrap.PentagonFactor.forced_two (a:=D.f 1) (b:=D.f 3) nd in2 two (by
    intro x u
    rcases (D.adj 2 x).mp (uses_legal g.symm law u) with l|r'|m
    · exact .inl l
    · exact .inr r'
    · have paired : mate r (D.f 2)=f := by rw [←outer]; exact g.invol _
      have xx : x=f := m.trans paired
      exact (safe (by rw [outer]; apply uses_symm; change Uses Q (D.f 2) f; rw [←xx]; exact u)).elim)
  have e43 := (CubicTrap.PentagonFactor.forced_two (a:=D.f 3) (b:=mate r (D.f 4)) nd in4 four (by
    intro x u
    rcases (D.adj 4 x).mp (uses_legal g.symm law u) with l|r'|m
    · exact .inl l
    · exact (free (uses_symm (r' ▸ u))).elim
    · exact .inr m)).1
  rcases CubicTrap.PentagonFactor.ShieldPort.four_run nd
    (fun eqv=> (show (1:Fin 5)≠3 by decide) (D.f.injective eqv))
    (fun eqv=> (show (2:Fin 5)≠4 by decide) (D.f.injective eqv))
    (uses_symm sides.1) sides.2 (uses_symm e43) with ⟨A,R,form⟩|⟨A,R,form⟩
  · let K := A++[D.f 1]
    have eqv : Q=K++D.f 2::D.f 3::D.f 4::R := by simpa [K,List.append_assoc] using form
    have kh : K≠[] := by simp [K]
    have hK := head
    rw [eqv,List.head?_append_of_ne_nil K kh] at hK
    have rn : R≠[] := by
      intro er
      exact four (.inr (by simp [form,er]))
    exact eleven_four_colour_adverse_repairs r ord H D center far outer K R hK (by simp [K]) rn c
      (eqv ▸ nd) (eqv ▸ law) (eqv ▸ span) (eqv ▸ missing) |> (eqv.symm ▸ ·)
  · have ed : k (D.f 0) (D.f 1)=true := by
      have rim := (D.adj 0 (D.f 1)).mpr (.inr (.inl rfl))
      simp only [k,withoutEdge,rim,Bool.true_and,decide_eq_true_eq]
      intro ex
      have bb : (frame r).block (D.f 1)=(frame r).block (D.f 0) :=
        CubicTrap.PentagonFactor.rim_blocks (frame r) D 1
      exact same_block_unmarked g bb ex
    have sh : Q=(A++[D.f 4,D.f 3])++D.f 2::D.f 1::R := by simpa [List.append_assoc] using form
    obtain ⟨U,rot,tip⟩ := CubicTrap.PentagonFactor.ShieldPort.expose_left head sh ed
    exact finish rot.reach (.inl tip)

/-- A change of the edge incident with a fixed first vertex requires the two
old endpoints to meet across a chord. At that moment the punctured path closes. -/
private theorem first_frozen {r : ZMod 11} {h a b : Vertex 11} {T Q : List (Vertex 11)}
    (nd : (a::b::T).Nodup) (law : EdgeChain (adj r) (a::b::T))
    (span : ∀x,x∈a::b::T ↔ x≠h) (bad : ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 (a::b::T))
    (whole : Rooted (adj r) (a::b::T) Q) : ∃S,Q=a::b::S := by
  induction whole with
  | refl => exact ⟨T,rfl⟩
  | @tail X Y pre step ih =>
    obtain ⟨V,rfl⟩ := ih
    have apart (z : Vertex 11) (last : (b::V).getLast?=some z) (x : Vertex 11) (mem : x∈[a]) :
        adj r z x=false := by
      obtain rfl : x=a := List.mem_singleton.mp mem
      cases edge : adj r z x with
      | false => rfl
      | true =>
        have rr := CubicTrap.PentagonFactor.Rooted.reach pre
        have perm := reach_perm rr
        have fullLast : (x::b::V).getLast?=some z := last
        exact (bad (restore rr (close_at (perm.nodup_iff.mpr nd) (reach_path (frame r).symm law rr)
          (fun t=>perm.mem_iff.trans (span t)) rfl fullLast edge))).elim
    obtain ⟨W,one,form⟩ := CubicTrap.PentagonFactor.split_right (L:=[a]) (R:=b::V) (List.cons_ne_nil _ _) step apart
    have hd : W.head?=some b := (show Rooted (adj r) (b::V) W from .single one).head
    obtain ⟨S,sh⟩ := List.head?_eq_some_iff.mp hd
    exact ⟨S,by simp [form,sh]⟩

/-- Arbitrary fixed-end rotations may insert and later remove the marked edge.
Only its absence in the final colour-omitting order is required. -/
theorem eleven_fixed_end_terminal_palette_descent (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    {Q : List (Vertex 11)} (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → Rooted (adj r) P Q →
    (¬Uses Q (H.f i) (mate r (H.f i))) → (∀x : Vertex 11,x.2=c → ¬Uses Q x (mate r x)) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd law span whole safe missing
  by_contra fail
  obtain ⟨B,keq⟩ := List.head?_eq_some_iff.mp head
  cases B with
  | nil =>
    rw [keq] at last
    exact (show (0:Fin 5)≠1 by decide) (D.f.injective (Option.some.inj last))
  | cons b B =>
    let T := B++D.f 2::D.f 3::D.f 4::R
    have pform : P=D.f 0::b::T := by simp [P,keq,T]
    have neq : b≠D.f 4 :=
      fun diff=>(List.nodup_append.mp nd).2.2 (by simp [keq] : b∈K) (by simp [diff])
    obtain ⟨S,qform⟩ := first_frozen (pform ▸ nd) (pform ▸ law) (pform ▸ span)
      (pform ▸ fail) (pform ▸ whole)
    have pre := whole.reach
    have perm := reach_perm pre
    have qn := perm.nodup_iff.mpr nd
    have no : ¬Uses Q (D.f 0) (D.f 4) := by
      rw [qform] at qn ⊢
      rw [CubicTrap.Alternating.first_uses (List.nodup_cons.mp qn).1]
      exact fun w=>neq (Option.some.inj w)
    apply fail (eleven_terminal_palette_descent r ord H D center far outer pre qn
      (reach_path (frame r).symm law pre) (fun x=>perm.mem_iff.trans (span x))
      (perm.mem_iff.mpr (by simp [P])) (perm.mem_iff.mpr (by simp [P]))
      (by simp [qform]) safe no c missing)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.eleven_terminal_palette_descent
#print axioms CubicTrap.HaarPentagon.eleven_fixed_end_terminal_palette_descent
