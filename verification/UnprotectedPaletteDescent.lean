import TerminalPaletteDescent

namespace CubicTrap.HaarPentagon
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.HaarPentagon.restore CubicTrap.HaarPentagon.close_at
  CubicTrap.HaarPentagon.first_frozen from TerminalPaletteDescent
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.Alternating.first_uses CubicTrap.Alternating.peel_uses from LadderDegree

/-- A four-colour order with endpoint 0 using its matching edge repairs,
whether or not the opposite matching edge at port 2 is currently present. -/
theorem eleven_matched_root_four_colour (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    {Q : List (Vertex 11)} (nd : Q.Nodup) (law : EdgeChain (adj r) Q)
    (span : ∀x,x∈Q ↔ x≠h) (all : ∀j,D.f j∈Q) (hd : Q.head?=some (D.f 0))
    (m0 : Uses Q (D.f 0) (mate r (D.f 0))) (c : Fin 5)
    (missing : ∀x : Vertex 11,x.2=c → ¬Uses Q x (mate r x)) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 Q := by
  let g := frame r
  let f := H.f i
  have diff {i j : Fin 5} (h : i≠j) : D.f i≠D.f j := fun eqv=>h (D.f.injective eqv)
  have free (j : Fin 5) : ¬Uses Q (D.f 0) (D.f j) :=
    fun u=>(not_end_of_two nd (D.external 0 j) m0 u).1 hd
  by_cases safe : ¬Uses Q f (mate r f)
  · exact eleven_terminal_palette_descent r ord H D center far outer .start nd law span (all 2) (all 4) hd safe (free 4) c missing
  have u2 : Uses Q (D.f 2) f := by
    have used := Classical.not_not.mp safe
    change Uses Q (H.f i) (mate r (H.f i)) at used
    rw [outer] at used
    exact uses_symm used
  by_contra bad
  have noside (j : Fin 5) (is : j=1 ∨ j=4) : ¬IsEnd Q (D.f j) := by
    rintro (head|last)
    · apply (fun eqv=>(show (0 : Fin 5)≠j by rcases is with rfl|rfl <;> decide) (D.f.injective eqv))
      exact Option.some.inj (hd.symm.trans head)
    · apply bad (CubicTrap.HaarPentagon.close_at nd law span hd last ?_)
      rcases is with rfl|rfl
      · exact (D.adj ..).mpr (.inl rfl)
      · exact (D.adj ..).mpr (.inr (.inl rfl))
  have one := CubicTrap.PentagonFactor.forced_two (a:=D.f 2) (b:=mate r (D.f 1))
    nd (all 1) (noside 1 (.inl rfl)) (by
      intro x u
      rcases (D.adj 1 x).mp (uses_legal g.symm law u) with a|b|m
      · exact (free 1 (uses_symm (a ▸ u))).elim
      · exact .inl b
      · exact .inr m)
  have four := CubicTrap.PentagonFactor.forced_two (a:=D.f 3) (b:=mate r (D.f 4))
    nd (all 4) (noside 4 (.inr rfl)) (by
      intro x u
      rcases (D.adj 4 x).mp (uses_legal g.symm law u) with a|b|m
      · exact .inl a
      · exact (free 4 (uses_symm (b ▸ u))).elim
      · exact .inr m)
  have mf : mate r (D.f 2)=f := by rw [←outer]; exact g.invol _
  have notf (j : Fin 5) : f≠D.f j := mf ▸ D.external 2 j
  have n23 : ¬Uses Q (D.f 3) (D.f 2) := by
    intro u
    rcases neighbors_of_two nd (Ne.symm (notf 1)) (uses_symm one.1) u2 (uses_symm u) with a|b
    · exact diff (by decide : (3:Fin 5)≠1) a
    · exact notf 3 b.symm
  have last : Q.getLast?=some (D.f 3) := by
    by_contra nt
    have notEnd : ¬IsEnd Q (D.f 3) := by
      rintro (a|b)
      · exact diff (by decide : (0:Fin 5)≠3) (Option.some.inj (hd.symm.trans a))
      · exact nt b
    have three := CubicTrap.PentagonFactor.forced_two (a:=D.f 4) (b:=mate r (D.f 3))
      nd (all 3) notEnd (by
        intro x u
        rcases (D.adj 3 x).mp (uses_legal g.symm law u) with a|b|m
        · exact (n23 (a ▸ u)).elim
        · exact .inl b
        · exact .inr m)
    have act (j : Fin 5) : Uses Q (D.f j) (mate r (D.f j)) := by
      fin_cases j
      · exact m0
      · exact one.2
      · change Uses Q (D.f 2) (mate r (D.f 2)); rw [mf]; exact u2
      · exact three.2
      · exact four.2
    let z : Vertex 11 := ((D.f 0).1,c)
    obtain ⟨j,eqv⟩ := CubicTrap.PentagonFactor.rim_surject (frame r) D (z:=z) rfl
    exact missing z rfl (eqv ▸ act j)
  have chord := (D.adj 3 (D.f 2)).mpr (.inl rfl)
  obtain ⟨y,U,pv⟩ := pivot_at last (all 2) (diff (by decide : (2:Fin 5)≠3)) chord
  have pre : Rooted (adj r) Q U := .single pv.move
  have perm := reach_perm pre.reach
  have ndU := perm.nodup_iff.mpr nd
  have lawU := reach_path g.symm law pre.reach
  have spanU (x : Vertex 11) := perm.mem_iff.trans (span x)
  have hdU := pre.head.trans hd
  rcases neighbors_of_two nd (Ne.symm (notf 1)) (uses_symm one.1) u2
    (CubicTrap.SwitchGeometry.pivot_used pv) with near|lost
  · have tl : U.getLast?=some (D.f 1) := near ▸ pv.last
    exact bad (CubicTrap.HaarPentagon.restore pre.reach
      (CubicTrap.HaarPentagon.close_at ndU lawU spanU hdU tl ((D.adj ..).mpr (.inl rfl))))
  · have un : ¬Uses U (D.f 2) f := by
      rw [←lost]
      exact pv.deletes_successor nd (fun eqv=>notf 3 (eqv.trans lost).symm)
    have safeU : ¬Uses U (H.f i) (mate r (H.f i)) := by
      rw [outer]; exact fun u=>un (uses_symm u)
    have un04 : ¬Uses U (D.f 0) (D.f 4) := pv.keeps_absent (free 4) (by
      intro ex
      rcases Sym2.eq_iff.mp ex with a|b
      · exact diff (by decide : (0:Fin 5)≠2) a.1
      · exact diff (by decide : (0:Fin 5)≠3) b.1)
    have missU (x : Vertex 11) (col : x.2=c) : ¬Uses U x (mate r x) :=
      pv.keeps_absent (missing x col) (Ne.symm (same_block_unmarked g (f:=x)
        ((CubicTrap.PentagonFactor.rim_blocks g D 2).trans (CubicTrap.PentagonFactor.rim_blocks g D 3).symm)))
    exact bad (eleven_terminal_palette_descent r ord H D center far outer pre.reach ndU lawU spanU
      (perm.mem_iff.mpr (all 2)) (perm.mem_iff.mpr (all 4)) hdU safeU un04 c missU)

/-- Once the initial prefix from port 0 to port 1 makes a genuine exterior
excursion, every fixed-end rotation orbit meeting any omitted-colour order
admits repair. The shield may be used at any time, including at the target. -/
theorem eleven_excursion_palette_descent (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (excursion : 3≤K.length) {Q : List (Vertex 11)} (c : Fin 5) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → Rooted (adj r) P Q →
    (∀x : Vertex 11,x.2=c → ¬Uses Q x (mate r x)) → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd law span whole missing
  by_contra bad
  obtain ⟨B,keq⟩ := List.head?_eq_some_iff.mp head
  cases B with
  | nil => simp [keq] at excursion
  | cons b B =>
    let T := B++D.f 2::D.f 3::D.f 4::R
    have form : P=D.f 0::b::T := by simp [P,keq,T]
    have before : b≠D.f 4 := fun eqv=>(List.nodup_append.mp nd).2.2
      (by simp [keq] : b∈K) (by simp [eqv])
    have bfirst : b≠D.f 1 := by
      have nB : B≠[] := by rintro rfl; simp [keq] at excursion
      have finalB : B.getLast?=some (D.f 1) := by
        have eqK : K=[D.f 0,b]++B := keq
        rwa [eqK,List.getLast?_append_of_ne_nil _ nB] at last
      have ndK := (List.nodup_append.mp nd).1
      rw [keq] at ndK
      intro same
      exact (List.nodup_cons.mp (List.nodup_cons.mp ndK).2).1 (same.symm ▸ List.mem_of_getLast? finalB)
    have initlaw : (D.f 0::b::T).Chain' (fun x y=>adj r x y=true) := form ▸ law
    have old : adj r (D.f 0) b=true := (List.chain'_cons.mp initlaw).1
    have matchB : b=mate r (D.f 0) := ((D.adj 0 b).mp old).resolve_left before |>.resolve_left bfirst
    obtain ⟨U,newQ⟩ := CubicTrap.HaarPentagon.first_frozen (form ▸ nd) (form ▸ law) (form ▸ span)
      (form ▸ bad) (form ▸ whole)
    have pre := whole.reach
    have pm := reach_perm pre
    have all (j : Fin 5) : D.f j∈Q := by
      apply pm.mem_iff.mpr
      fin_cases j
      · exact List.mem_append_left _ (by simp [keq])
      · exact List.mem_append_left _ (List.mem_of_getLast? last)
      all_goals simp [P]
    have matchQ : Uses Q (D.f 0) (mate r (D.f 0)) := by
      rw [newQ,←matchB]
      exact (CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inl ⟨rfl,rfl⟩))
    exact bad (CubicTrap.HaarPentagon.restore pre (eleven_matched_root_four_colour r ord H D center far outer
      (pm.nodup_iff.mpr nd) (reach_path (frame r).symm law pre)
      (fun x=>pm.mem_iff.trans (span x)) all (by simp [newQ]) matchQ c missing))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.eleven_matched_root_four_colour
#print axioms CubicTrap.HaarPentagon.eleven_excursion_palette_descent
