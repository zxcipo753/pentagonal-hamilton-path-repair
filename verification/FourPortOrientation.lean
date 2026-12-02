import FourPortShieldArrival

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.ShieldEndpoint.follows from SeparatedPostTurn
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.used_oriented from PentSaturation
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity

variable {α ι : Type} {e : α → α → Bool}

private theorem four_run {S : List α} {a b c d : α} (nd : S.Nodup)
    (ac : a≠c) (bd : b≠d) (ab : Uses S a b) (bc : Uses S b c) (cd : Uses S c d) :
    (∃ L R, S=L++a::b::c::d::R) ∨ (∃ L R, S=L++d::c::b::a::R) := by
  have run {O : List α} (on : O.Nodup) (xy : Uses O b c) (yz : Uses O c d)
      (L R : List α) (sh : O=L++a::b::R) : ∃ U V, O=U++a::b::c::d::V := by
    subst O
    obtain ⟨T,rfl⟩ := CubicTrap.PentagonFactor.ShieldEndpoint.follows L R on xy ac
    have form : (L++[a])++b::c::T=L++a::b::c::T := by simp
    obtain ⟨W,rfl⟩ := CubicTrap.PentagonFactor.ShieldEndpoint.follows (L++[a]) T
      (form ▸ on) (form ▸ yz) bd
    exact ⟨L,W,rfl⟩
  rcases CubicTrap.PentagonFactor.used_oriented ab with ⟨L,R,sh⟩|⟨L,R,sh⟩
  · exact .inl (run nd bc cd L R sh)
  · have flip {x y} (u : Uses S x y) : Uses S.reverse x y := by simpa only [Uses,reverse_edges] using u
    obtain ⟨U,V,eqv⟩ := run (List.nodup_reverse.mpr nd) (flip bc) (flip cd)
      R.reverse L.reverse (by simp [sh,List.reverse_append,List.append_assoc])
    exact .inr ⟨V.reverse,U.reverse,by
      simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse eqv⟩

private theorem expose_left {P L R : List α} {w z a : α} (first : P.head?=some w)
    (form : P=L++z::a::R) (chord : e w a=true) :
    ∃Q, Rotations e 1 P Q ∧ Q.head?=some z := by
  let Q := R.reverse++a::(z::L.reverse).reverse
  have pv : Pivot e P.reverse w a z Q := ⟨by simpa using first,chord,R.reverse,L.reverse,
    by simp [form,List.reverse_append,List.append_assoc],rfl⟩
  exact ⟨Q.reverse,.left .start pv.move,by simpa using pv.last⟩

/-- Let the missing port of a four-port suffix be 0 and suppose both suffix
ends lie outside the pentagon. The shielded port has index 2 or 3. Starting
at the missing port of the whole order, one orientation of the forced
four-port segment exposes the shielded port in a single protected turn. -/
theorem four_port_orientation [DecidableEq α] (g : Frame α ι e) (D : Rim e g.mate)
    {K S : List α} {i : Fin 5} {f r d : α} (outer : g.mate f=D.f i)
    (nd : (K++S).Nodup) (law : EdgeChain e (K++S))
    (safe : ¬Uses (K++S) f (g.mate f)) (first : (K++S).head?=some (D.f 0))
    (head : S.head?=some r) (last : S.getLast?=some d)
    (ro : g.block r≠g.block (D.f 0)) (doff : g.block d≠g.block (D.f 0))
    (outerMem : D.f i∈S) (missing : D.f 0∉S) (occupied : ∀j : Fin 5,j≠0 → D.f j∈S) :
    (i=2 ∨ i=3) ∧
    ((∃Q, Rotations (withoutEdge e f (g.mate f)) 1 (K++S) Q ∧ Q.head?=some (D.f i)) ∨
      (i=2 ∧ ∃L R,S=L++D.f 1::D.f 2::D.f 3::D.f 4::R) ∨
      (i=3 ∧ ∃L R,S=L++D.f 4::D.f 3::D.f 2::D.f 1::R)) := by
  have ns := (List.nodup_append.mp nd).2.1
  have leg := (List.chain'_append.mp law).2.1
  have blk := CubicTrap.PentagonFactor.rim_blocks g D
  have interior (j : Fin 5) : ¬ IsEnd S (D.f j) := by
    rintro (hd|tl)
    · exact ro ((congrArg g.block (Option.some.inj (head.symm.trans hd))).trans (blk j))
    · exact doff ((congrArg g.block (Option.some.inj (last.symm.trans tl))).trans (blk j))
  have unused : ¬Uses S (D.f i) (g.mate (D.f i)) := by
    rw [←outer,g.invol]
    exact fun u=>safe (CubicTrap.PentagonFactor.prefix_uses K (uses_symm u))
  have both := CubicTrap.PentagonFactor.forced_two (a:=D.f (i-1)) (b:=D.f (i+1))
    ns outerMem (interior i) (by
      intro x u
      rcases (D.adj i _).mp (uses_legal g.symm leg u) with eq|eq|eq
      · exact .inl eq
      · exact .inr eq
      · exact False.elim (unused (eq ▸ u)))
  have one := (CubicTrap.PentagonFactor.forced_two (a:=D.f 2) (b:=g.mate (D.f 1))
    ns (occupied 1 (by decide)) (interior 1) (by
      intro x u
      rcases (D.adj 1 _).mp (uses_legal g.symm leg u) with eq|eq|eq
      · exact False.elim (missing (eq ▸ uses_mem_right u))
      · exact .inl eq
      · exact .inr eq)).1
  have four := (CubicTrap.PentagonFactor.forced_two (a:=D.f 3) (b:=g.mate (D.f 4))
    ns (occupied 4 (by decide)) (interior 4) (by
      intro x u
      rcases (D.adj 4 _).mp (uses_legal g.symm leg u) with eq|eq|eq
      · exact .inl eq
      · exact False.elim (missing (eq ▸ uses_mem_right u))
      · exact .inr eq)).1
  have far : i=2 ∨ i=3 := by
    fin_cases i
    · exact False.elim (missing outerMem)
    · exact False.elim (missing (uses_mem_right both.1))
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim (missing (uses_mem_right both.2))
  have middle : Uses S (D.f 2) (D.f 3) := by
    rcases far with rfl|rfl
    · exact both.2
    · exact uses_symm both.1
  have ne {j k : Fin 5} (diff : j≠k) : D.f j≠D.f k := fun eq => diff (D.f.injective eq)
  have shapes := four_run ns (ne (by decide : (1:Fin 5)≠3)) (ne (by decide : (2:Fin 5)≠4))
    one middle (uses_symm four)
  have chord (j : Fin 5) (rim : e (D.f 0) (D.f j)=true) :
      withoutEdge e f (g.mate f) (D.f 0) (D.f j)=true := by
    simp only [withoutEdge,rim,Bool.true_and,decide_eq_true_eq]
    exact same_block_unmarked g (blk j)
  refine ⟨far,?_⟩
  rcases far with rfl|rfl <;> rcases shapes with ⟨L,R,eqv⟩|⟨L,R,eqv⟩
  · exact .inr (.inl ⟨rfl,L,R,eqv⟩)
  · exact .inl (expose_left first (L:=(K++L)++[D.f 4,D.f 3]) (R:=R)
      (by simp [eqv,List.append_assoc]) (chord 1 ((D.adj ..).mpr (.inr (.inl rfl)))))
  · exact .inl (expose_left first (L:=(K++L)++[D.f 1,D.f 2]) (R:=R)
      (by simp [eqv,List.append_assoc]) (chord 4 ((D.adj ..).mpr (.inl rfl))))
  · exact .inr (.inr ⟨rfl,L,R,eqv⟩)

/-- In the simple quotient, a four-port suffix whose two ends lie outside
the outer pentagon repairs the physical near-spanning path, unless its
four consecutive ports have the adverse order relative to the missing port. -/
theorem four_port_complete_or_adverse [DecidableEq α] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h r d : α} {i j : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f j)
    {K S : List α} (nd : (K++S).Nodup) (law : EdgeChain e (K++S))
    (span : ∀v,v∈K++S ↔ v≠h) (safe : ¬Uses (K++S) (H.f i) (g.mate (H.f i)))
    (head : S.head?=some r) (last : S.getLast?=some d)
    (ro : g.block r≠g.block (D.f 0)) (doff : g.block d≠g.block (D.f 0))
    (outerMem : D.f j∈S) (missing : D.f 0∉S) (occupied : ∀k : Fin 5,k≠0 → D.f k∈S) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 (K++S) ∨
      (j=2 ∧ ∃L R,S=L++D.f 1::D.f 2::D.f 3::D.f 4::R) ∨
      (j=3 ∧ ∃L R,S=L++D.f 4::D.f 3::D.f 2::D.f 1::R) := by
  have alive : D.f 0≠h := fun eqv=>outer_block_away_from_hole g simple H center far
    (((congrArg g.block outer).trans (CubicTrap.PentagonFactor.rim_blocks g D j)).trans
      (congrArg g.block eqv))
  have one : ∀v,g.block v=g.block (D.f 0) → v∉S → v=D.f 0 := by
    intro v loc out
    obtain ⟨k,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g D loc
    by_cases zero : k=0
    · rw [zero]
    · exact (out (occupied k zero)).elim
  have first := (missing_is_hole_or_tip g nd law (fun v=>(span v).2) head ro missing one).resolve_left alive
  rcases (four_port_orientation g D outer nd law safe first head last ro doff outerMem
    missing occupied).2 with ⟨Q,run,tip⟩|adverse
  · exact .inl (ShieldEndpoint.reached_outer_completes G g rep H center far nd law span safe
      run.reach (.inl (outer ▸ tip)))
  · exact .inr adverse

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.four_port_orientation
#print axioms CubicTrap.PentagonFactor.ShieldPort.four_port_complete_or_adverse
