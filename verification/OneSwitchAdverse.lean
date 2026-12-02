import AllAdverseRepair

namespace CubicTrap.HaarPentagon.AllAdverse
open OriginalContact110 ElevenAtlas ElevenAtlasCoverage PackedTurns
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor RootMoves
open private Posa.map_rightMoves from Transport
open private CubicTrap.HaarPentagon.natural_parameter from ElevenAdverseRepair
open private CubicTrap.HaarPentagon.vertex_code from AdverseCoordinates11
open private CubicTrap.PackedTurns.before_byte CubicTrap.PackedTurns.last_byte from PackedPhysicalTurns

/-- The two possible stopping conditions before recutting a closed punctured path. -/
def ExposureOrClosure {V : Type} (edge : V → V → Bool) (h : V) (Q : List V) : Prop :=
  ∃ a b, Q.head? = some a ∧ Q.getLast? = some b ∧
    (edge a h = true ∨ edge b h = true ∨ edge b a = true)

private theorem physical_goal {r : ZMod 11} {edge : Nat → Nat → Bool} {h : Nat} {P : List Nat}
    (sound : ∀ x y, x < 110 → edge x y = true → adj r (vtx x) (vtx y) = true)
    (ne : P ≠ []) (small : ∀ x ∈ P, x < 110)
    (ok : goalUsing edge h (pair P) = true ∨ goalUsing edge h (pair P.reverse) = true) :
    ExposureOrClosure (adj r) (vtx h) (P.map vtx) := by
  obtain ⟨a, ha⟩ : ∃ a, P.head? = some a :=
    Option.isSome_iff_exists.mp (by cases P <;> simp_all)
  obtain ⟨b, hb⟩ : ∃ b, P.getLast? = some b :=
    Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have sa := small a (List.mem_of_mem_head? (by simp [ha]))
  have sb := small b (List.mem_of_getLast? hb)
  refine ⟨vtx a, vtx b, by simp [ha], by simp [hb], ?_⟩
  simp only [goalUsing, pair, List.reverse_reverse, CubicTrap.PackedTurns.before_byte small ha,
    CubicTrap.PackedTurns.last_byte small hb, Bool.or_eq_true] at ok
  rcases ok with ((u|u)|u)|((u|u)|u)
  · exact .inl (sound _ _ sa u)
  · exact .inr (.inl (sound _ _ sb u))
  · exact .inr (.inr (sound _ _ sb u))
  · exact .inr (.inl (sound _ _ sb u))
  · exact .inl (sound _ _ sa u)
  · exact .inr (.inr ((frame r).symm _ _ (sound _ _ sa u)))

private theorem rooted_map {V W : Type} {e : V → V → Bool} {g : W → W → Bool}
    (f : V → W) (edges : ∀ x y, g (f x) (f y) = e x y)
    {P Q : List V} (turns : Rooted e P Q) : Rooted g (P.map f) (Q.map f) := by
  induction turns with
  | refl => exact .refl
  | @tail u v _ step ih =>
    apply ih.tail
    rw [Posa.map_rightMoves e g f u (fun x _ y _ => (edges x y).symm)]
    exact List.mem_map_of_mem step

/-- Two rooted phases in the actual graph, with reversal at their junction.
Either phase can have length zero. The goal refers to the last order of the
second phase, before any further turns along a punctured cycle. -/
theorem adverse_one_switch_of_cells (cells : AllCells) (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃ A B, Rooted (adj r) P A ∧ Rooted (adj r) A.reverse B ∧ ExposureOrClosure (adj r) h B := by
  intro P nd law span
  obtain ⟨v, so, row, k, hk, atHole⟩ := adverse_local_coordinates r ord H D center far outer
  let E := localVertex r ord (D.f 0) v
  let s := localParameter r v
  let W := P.map E
  let L := W.map lab
  have ah : E h=atlasHole s k.val := by simpa [ElevenAtlas.atlasHole] using atHole
  obtain ⟨hd, F, y, T, shape⟩ := local_label_strip r ord (D.f 0) v D K R row head last nz
  have ph : Physical s.val k.val 5 L :=
    DenseEleven.uncoloured_physical r ord (D.f 0) v P h k nd law span ah hd ⟨F,y,T,shape⟩
  have rr : s.val ∈ [3,4,5,9] := by simpa using CubicTrap.HaarPentagon.natural_parameter s so
  have hh : k.val=0 ∨ k.val=4 := hk.elim (fun h => .inl (h ▸ rfl)) (fun h => .inr (h ▸ rfl))
  obtain ⟨d, fin⟩ : ∃d, L.getLast?=some d := by
    apply Option.isSome_iff_exists.mp
    apply List.getLast?_isSome.mpr
    intro empty
    have size := ph.size
    simp [empty] at size
  have small x (hx : x ∈ L) := ((ph.span x).mp hx).1
  obtain ⟨fuel, ok⟩ := cells s.val k.val L d rr hh ph fin (small _ (List.mem_of_getLast? fin))
  obtain ⟨A,B,ap,bp,first,second,goal⟩ := oneSwitchTest_sound (tableEdge_sound rr)
    (tableNear (nearTable s.val)) (goalUsing (tableEdge (edgeTable s.val)) (hole s.val k.val))
    fuel ph.size small ok
  have pm : B.Perm L := bp.trans (A.reverse_perm.trans ap)
  have ne : B≠[] := by intro empty; have size := pm.length_eq.trans ph.size; simp [empty] at size
  obtain ⟨a,b,headB,lastB,hit⟩ := physical_goal (tableEdge_sound rr) ne
    (fun x hx=>small x (pm.mem_iff.mp hx)) goal
  have undone : L.map vtx=W := by simp [L,List.map_map,Function.comp_def,CubicTrap.HaarPentagon.vertex_code]
  have hcode : vtx (hole s.val k.val)=E h := by
    rw [←chart_hole_code s k,CubicTrap.HaarPentagon.vertex_code,ah]
  have back (x y : Vertex 11) : adj r (E.symm x) (E.symm y)=adj s x y := by
    simpa only [E,Equiv.apply_symm_apply] using (local_adj r ord (D.f 0) (E.symm x) (E.symm y) v).symm
  let U := A.map vtx
  let V := B.map vtx
  have first' : Rooted (adj s) W U := by simpa only [undone,ZMod.natCast_zmod_val] using first
  have second' : Rooted (adj s) U.reverse V := by simpa only [U,V,List.map_reverse,ZMod.natCast_zmod_val] using second
  have go : adj s a (E h)=true ∨ adj s b (E h)=true ∨ adj s b a=true := by
    simpa only [hcode,ZMod.natCast_zmod_val] using hit
  refine ⟨U.map E.symm,V.map E.symm,?_,?_,E.symm a,E.symm b,?_,?_,?_⟩
  · simpa [W,E,List.map_map,Function.comp_def] using rooted_map E.symm back first'
  · simpa only [List.map_reverse] using rooted_map E.symm back second'
  · simp only [List.head?_map, show V.head? = some a from headB]
    rfl
  · simp only [List.getLast?_map, show V.getLast? = some b from lastB]
    rfl
  · rcases go with g|g|g
    · exact .inl (by simpa only [Equiv.symm_apply_apply] using (back a (E h)).trans g)
    · exact .inr (.inl (by simpa only [Equiv.symm_apply_apply] using (back b (E h)).trans g))
    · exact .inr (.inr ((back b a).trans g))

end CubicTrap.HaarPentagon.AllAdverse
#print axioms CubicTrap.HaarPentagon.AllAdverse.adverse_one_switch_of_cells
