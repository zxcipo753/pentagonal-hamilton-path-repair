import HaarStatic
import PuncturedRim
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.closed_path_support from HaarStatic
open private forced_two impossible_end from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- There is a path edge out of every subset that meets but does not contain
the support of a path ordering. -/
private theorem leaves_set {P : List α} (S : α → Prop) {x w : α} (xm : x∈P) (sx : S x)
    (wm : w∈P) (sw : ¬S w) :
    ∃a b, Uses P a b ∧ S a ∧ ¬S b := by
  classical
  by_contra no
  have closed {a b} (edge : Uses P a b) : S a ↔ S b := by
    exact ⟨fun ha => by_contra (fun hb => no ⟨a,b,edge,ha,hb⟩),
      fun hb => by_contra (fun ha => no ⟨b,a,uses_symm edge,hb,ha⟩)⟩
  cases P with
  | nil => simp at xm
  | cons a t =>
    by_cases starts : S a
    · exact (CubicTrap.HaarPentagon.closed_path_support (fun v => ¬S v)
        (fun edge => (closed edge).not) rfl (not_not_intro starts) w wm) sw
    · exact CubicTrap.HaarPentagon.closed_path_support S (fun edge => closed edge) rfl starts x xm sx

/-- If both far ports were endpoints, their available neighbours trap the
entire path inside the pentagon or on the single edge joining the endpoints.
If neither were an endpoint, the path would contain the whole rim. -/
theorem far_tip_dichotomy (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : P.Chain' (fun v w => e v w=true)) (all : ∀t,B.f t∈P)
    (outside : ∃w∈P,∀t,w≠B.f t) (mid : ¬IsEnd P (B.f 1))
    (off : ∀t : Fin 5,(t=1 ∨ t=3 ∨ t=4) → ¬Uses P (B.f t) (g.mate (B.f t))) :
    (IsEnd P (B.f 3) ∧ ¬IsEnd P (B.f 4)) ∨ (IsEnd P (B.f 4) ∧ ¬IsEnd P (B.f 3)) := by
  classical
  have sep {i j : Fin 5} (ne : i≠j) : B.f i≠B.f j := fun eqv => ne (B.f.injective eqv)
  have allowed (t : Fin 5) (selected : t=1 ∨ t=3 ∨ t=4) {v} (used : Uses P (B.f t) v) :
      v=B.f (t-1) ∨ v=B.f (t+1) := by
    rcases (B.adj t v).mp (uses_legal g.symm leg used) with a|a|a
    · exact .inl a
    · exact .inr a
    · exact (off t selected (a ▸ used)).elim
  have pair (t : Fin 5) (sel : t=1 ∨ t=3 ∨ t=4) (no : ¬IsEnd P (B.f t)) :
      Uses P (B.f t) (B.f (t-1)) ∧ Uses P (B.f t) (B.f (t+1)) :=
    forced_two nd (all t) no (fun _ used => allowed t sel used)
  have midEdges := pair 1 (.inl rfl) mid
  have midPrev : Uses P (B.f 1) (B.f 0) := midEdges.1
  have midNext : Uses P (B.f 1) (B.f 2) := midEdges.2
  obtain ⟨w,wm,sw⟩ := outside
  obtain ⟨a,b,edge,⟨t,rfl⟩,leaves⟩ := leaves_set (fun v => ∃t,v=B.f t) (all 0) ⟨0,rfl⟩ wm
    (fun ⟨k,hw⟩ => sw k hw)
  have inRim {k : Fin 5} (here : b=B.f k) : False := leaves ⟨k,here⟩
  have mustLeave (k j : Fin 5) (ne : k≠j) (u : Uses P (B.f t) (B.f k))
      (v : Uses P (B.f t) (B.f j)) : False :=
    (neighbors_of_two nd (sep ne) u v edge).elim inRim inRim
  have forbidden : t≠1 ∧ t≠3 ∧ t≠4 := by
    have avoid (sel : t=1 ∨ t=3 ∨ t=4) : False :=
      (allowed t sel edge).elim inRim inRim
    exact ⟨fun ht => avoid (.inl ht),fun ht => avoid (.inr (.inl ht)),fun ht => avoid (.inr (.inr ht))⟩
  have sides : t=0 ∨ t=2 := (show ∀j:Fin 5,j≠1 → j≠3 → j≠4 → j=0 ∨ j=2 by decide)
    t forbidden.1 forbidden.2.1 forbidden.2.2
  have eitherTip : IsEnd P (B.f 3) ∨ IsEnd P (B.f 4) := by
    by_contra! neither
    have f3 : Uses P (B.f 3) (B.f 2) := (pair 3 (.inr (.inl rfl)) neither.1).1
    have f4 : Uses P (B.f 4) (B.f 0) := (pair 4 (.inr (.inr rfl)) neither.2).2
    rcases sides with rfl|rfl
    · exact mustLeave 1 4 (by decide) (uses_symm midPrev) (uses_symm f4)
    · exact mustLeave 1 3 (by decide) (uses_symm midNext) (uses_symm f3)
  have notBoth (z3 : IsEnd P (B.f 3)) (z4 : IsEnd P (B.f 4)) : False := by
    have no34 : ¬Uses P (B.f 3) (B.f 4) := by
      intro both
      obtain ⟨u,v,join,within,far⟩ := leaves_set
        (fun x => x=B.f 3 ∨ x=B.f 4) (all 3) (.inl rfl) (all 1)
        (fun h => h.elim (sep (by decide)) (sep (by decide)))
      rcases within with rfl|rfl
      · exact impossible_end nd (fun eqv => far (.inr eqv)) join both z3
      · exact impossible_end nd (fun eqv => far (.inl eqv)) join (uses_symm both) z4
    have neighbour (k j : Fin 5) (nk : k≠j) : ∃v, Uses P (B.f k) v := by
      obtain ⟨u,v,uv,rfl,_⟩ := leaves_set (fun x => x=B.f k) (all k) rfl (all j) (sep nk.symm)
      exact ⟨v,uv⟩
    obtain ⟨v,uv⟩ := neighbour 3 1 (by decide)
    have f3 : Uses P (B.f 3) (B.f 2) := by
      rcases allowed 3 (.inr (.inl rfl)) uv with h|h
      · exact h ▸ uv
      · exact (no34 (h ▸ uv)).elim
    obtain ⟨v,zv⟩ := neighbour 4 1 (by decide)
    have f4 : Uses P (B.f 4) (B.f 0) := by
      rcases allowed 4 (.inr (.inr rfl)) zv with h|h
      · exact (no34 (uses_symm (h ▸ zv))).elim
      · exact h ▸ zv
    rcases sides with rfl|rfl
    · exact mustLeave 1 4 (by decide) (uses_symm midPrev) (uses_symm f4)
    · exact mustLeave 1 3 (by decide) (uses_symm midNext) (uses_symm f3)
  exact eitherTip.elim (fun e => .inl ⟨e,notBoth e⟩) (fun e => .inr ⟨e,fun t => notBoth t e⟩)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.far_tip_dichotomy
