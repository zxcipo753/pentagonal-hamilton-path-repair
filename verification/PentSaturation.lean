import PentTwoPorts
import PentEscapeFrame
import FrontSquareModel
import FrontCloseBound

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.Alternating.peel_uses CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.can_turn from PentEscape

variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

def MaximumAt (g : Frame α ι e) (p : List α) :=
  ∀ q, Reach e p q → matchCount g.mate q ≤ matchCount g.mate p

private theorem present_end {p q : List α} (trap : Trapped e p) (r : Reach e p q)
    {z x : α} (ez : IsEnd q z) (ax : e z x=true) : x∈q := by
  rcases ez with head|last
  · have h := (trap q r).2 z (by simpa using head) x ax
    simpa using h
  · exact (trap q r).1 z last x ax

theorem maximal_end_uses (g : Frame α ι e) {p q : List α} (trap : Trapped e p)
    (max : MaximumAt g p) (r : Reach e p q) (eqv : matchCount g.mate q=matchCount g.mate p)
    {z : α} (hz : IsEnd q z) : Uses q z (g.mate z) := by
  by_contra absent
  have adj := (g.adj z (g.mate z)).mpr (.inl rfl)
  have sep : g.mate z ≠ z := fun eq => g.outside z (congrArg g.block eq)
  obtain ⟨t,move,gain⟩ := mate_rotation_gain hz (present_end trap r hz adj) sep absent adj g.invol
  have bound := max t (tailReach r move.reach)
  omega

private theorem used_oriented {p : List α} {x y : α} (h : Uses p x y) :
    CubicTrap.PentEscape.Next p x y ∨ CubicTrap.PentEscape.Next p y x := by
  induction p with
  | nil => simp [Uses,edges] at h
  | cons a l ih =>
    cases l with
    | nil => simp [Uses,edges] at h
    | cons b l =>
      rcases (CubicTrap.Alternating.peel_uses ..).mp h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|tail
      · exact .inl ⟨[],l,rfl⟩
      · exact .inr ⟨[],l,rfl⟩
      · rcases ih tail with ⟨s,t,eq⟩|⟨s,t,eq⟩
        · exact .inl ⟨a::s,t,congrArg (a::·) eq⟩
        · exact .inr ⟨a::s,t,congrArg (a::·) eq⟩

private theorem prior_edge {p : List α} {x u v : α} (nd : p.Nodup) (ne : x≠v)
    (used : Uses p u x) (dir : CubicTrap.PentEscape.Next p u v) : CubicTrap.PentEscape.Next p x u := by
  obtain ⟨l,r,rfl⟩ := dir
  have sides := (CubicTrap.Alternating.split_uses l (v::r) u x nd).mp used
  have last : l.getLast? = some x := sides.resolve_right (fun h => ne (Option.some.inj h).symm)
  rcases List.eq_nil_or_concat l with rfl|⟨s,t,rfl⟩
  · simp at last
  · have tx : t=x := by simpa [List.concat_eq_append] using last
    subst t
    refine ⟨s,v::r,?_⟩
    simp [List.concat_eq_append]

private theorem forced_two {p : List α} {x a b : α} (nd : p.Nodup) (inP : x∈p)
    (inside : ¬ IsEnd p x) (restr : ∀ c, Uses p x c → c=a ∨ c=b) : Uses p x a ∧ Uses p x b := by
  obtain ⟨c,d,cd,hc,hd⟩ := interior_two nd inP (fun h => inside (.inl h)) (fun h => inside (.inr h))
  rcases restr c hc with rfl|rfl <;> rcases restr d hd with rfl|rfl <;> first | exact ⟨hc,hd⟩ | exact ⟨hd,hc⟩ | exact (cd rfl).elim

private theorem impossible_end {p : List α} (nd : p.Nodup) {a b z} (ne : a ≠ b)
    (u : Uses p z a) (v : Uses p z b) (tip : IsEnd p z) : False := by
  rcases tip with h|h
  · exact (not_end_of_two nd ne u v).1 h
  · exact (not_end_of_two nd ne u v).2 h

/-- The two finite tests needed to force saturation. -/
structure StableTwo (g : Frame α ι e) (p : List α) : Prop where
  covered : ∀ {n q}, n ≤ 1 → Rotations e n p q →
    ∀ {z x}, IsEnd q z → e z x=true → x∈q
  ceiling : ∀ {n q}, n ≤ 2 → Rotations e n p q → matchCount g.mate q ≤ matchCount g.mate p

theorem StableTwo.of_trapped {p : List α} (trap : Trapped e p) (max : MaximumAt g p) :
    StableTwo g p :=
  by
  constructor
  · intro n q _ reach z x endz adj
    exact present_end trap reach.reach endz adj
  · intro n q _ reach
    exact max _ reach.reach

private theorem local_end_uses (g : Frame α ι e) {p q : List α} (st : StableTwo g p)
    {n} (small : n ≤ 1) (r : Rotations e n p q) (eqv : matchCount g.mate q=matchCount g.mate p)
    {z : α} (hz : IsEnd q z) : Uses q z (g.mate z) := by
  by_contra absent
  have adj := (g.adj z (g.mate z)).mpr (.inl rfl)
  have sep : g.mate z ≠ z := fun eq => g.outside z (congrArg g.block eq)
  obtain ⟨t,move,gain⟩ := mate_rotation_gain hz (st.covered small r hz adj) sep absent adj g.invol
  have upper := st.ceiling (n:=n+1) (by omega) (r.trans move)
  omega

/-- At a matching-count maximum, an endpoint cannot expose a vertex with an
unused matching edge by a neutral rotation. -/
private theorem neutral_tip_matched (g : Frame α ι e) {p : List α} (st : StableTwo g p) (legal : p.Chain' (fun a b => e a b=true)) {z a y}
    (last : p.getLast?=some z) (arc : e z a=true)
    (dir : CubicTrap.PentEscape.Next p a y) (az : g.mate a≠z) (ay : g.mate a≠y) :
    Uses p y (g.mate y) := by
  classical
  obtain ⟨q,move,ey,bal⟩ := CubicTrap.PentEscape.can_turn last arc dir
  have sc := matchCount_neutral g.mate g.invol bal az ay
  have good := local_end_uses g st (by decide : 1 ≤ 1) (.right .start move) sc (.inr ey)
  have eqm := (neutral_right g legal move sc.symm).1
  have pred := (marked_pair g.mate g.invol y (g.mate y)).mpr rfl
  have member : s(y,g.mate y) ∈ matchingEdges g.mate q := Multiset.mem_filter.mpr ⟨good,pred⟩
  rw [←eqm] at member
  exact (Multiset.mem_filter.mp member).1

/-- The active end of a trapped maximizing ordering with nonadjacent ends
lies in a complete pentagon, and every matching edge on that pentagon is used. -/
theorem local_rim_structure (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (st : StableTwo g p) (last : p.getLast?=some (B.f 0))
    (apart : ∀ a, p.head?=some a → e (B.f 0) a=false) :
    (∀ i, Uses p (B.f i) (g.mate (B.f i))) ∧ (∀ i, i≠0 → ¬ IsEnd p (B.f i)) := by
  have d {i j : Fin 5} (h : i≠j) : B.f i ≠ B.f j := fun eq => h (B.f.injective eq)
  have tip : IsEnd p (B.f 0) := .inr last
  have use0 := local_end_uses g st (by decide : 0≤1) .start rfl tip
  have ne₁ : e (B.f 0) (B.f 1)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have ne₄ : e (B.f 0) (B.f 4)=true := (B.adj ..).mpr (.inl rfl)
  have inside {i} (ne : i≠0) (adj : e (B.f 0) (B.f i)=true) : ¬IsEnd p (B.f i) := by
    rintro (head|tail)
    · rw [apart _ head] at adj; contradiction
    · exact ne (B.f.injective (Option.some.inj (tail.symm.trans last)))
  have nozero (i : Fin 5) (u : Uses p (B.f i) (B.f 0)) : False :=
    impossible_end nd (B.external 0 i) use0 (uses_symm u) tip
  obtain ⟨u12,m1⟩ := forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) nd
    (st.covered (by decide : 0≤1) .start tip ne₁) (inside (by decide) ne₁) (by
    intro c uc
    rcases (B.adj 1 c).mp (uses_legal g.symm legal uc) with eq|eq|eq
    · exact (nozero 1 (eq ▸ uc)).elim
    · exact .inl eq
    · exact .inr eq)
  obtain ⟨u43,m4⟩ := forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) nd
    (st.covered (by decide : 0≤1) .start tip ne₄) (inside (by decide) ne₄) (by
    intro c uc
    rcases (B.adj 4 c).mp (uses_legal g.symm legal uc) with eq|eq|eq
    · exact .inl eq
    · exact (nozero 4 (eq ▸ uc)).elim
    · exact .inr eq)
  have interior {i j : Fin 5} (use : Uses p (B.f j) (B.f i)) : ¬ IsEnd p (B.f i) :=
    fun endi => impossible_end nd (B.external i j)
      (local_end_uses g st (by decide : 0≤1) .start rfl endi) (uses_symm use) endi
  have not23 : ¬ Uses p (B.f 2) (B.f 3) := by
    intro u23
    rcases used_oriented u23 with h|h
    · have dir := prior_edge nd (d (by decide : (1:Fin 5)≠3)) (uses_symm u12) h
      have m2 := neutral_tip_matched g st legal last ne₁ dir (B.external 1 0) (B.external 1 2)
      rcases neighbors_of_two nd (d (by decide : (1:Fin 5)≠3)) (uses_symm u12) u23 m2 with eq|eq
      · exact B.external 2 1 eq
      · exact B.external 2 3 eq
    · have dir := prior_edge nd (d (by decide : (4:Fin 5)≠2)) (uses_symm u43) h
      have m3 := neutral_tip_matched g st legal last ne₄ dir (B.external 4 0) (B.external 4 3)
      rcases neighbors_of_two nd (d (by decide : (4:Fin 5)≠2)) (uses_symm u43) (uses_symm u23) m3 with eq|eq
      · exact B.external 3 4 eq
      · exact B.external 3 2 eq
  have m2 := (forced_two (a:=B.f 1) (b:=g.mate (B.f 2)) nd (uses_mem_right u12) (interior u12) (by
    intro c uc
    rcases (B.adj 2 c).mp (uses_legal g.symm legal uc) with eq|eq|eq
    · exact .inl eq
    · exact (not23 (eq ▸ uc)).elim
    · exact .inr eq)).2
  have m3 := (forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) nd (uses_mem_right u43) (interior u43) (by
    intro c uc
    rcases (B.adj 3 c).mp (uses_legal g.symm legal uc) with eq|eq|eq
    · exact (not23 (uses_symm (eq ▸ uc))).elim
    · exact .inl eq
    · exact .inr eq)).2
  constructor
  · intro i; fin_cases i <;> assumption
  · intro i ne
    fin_cases i
    · exact (ne rfl).elim
    · exact inside (by decide) ne₁
    · exact interior u12
    · exact interior u43
    · exact inside (by decide) ne₄

theorem maximal_rim_structure (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (trap : Trapped e p) (max : MaximumAt g p) (last : p.getLast?=some (B.f 0))
    (apart : ∀ a, p.head?=some a → e (B.f 0) a=false) :
    (∀ i, Uses p (B.f i) (g.mate (B.f i))) ∧ (∀ i, i≠0 → ¬ IsEnd p (B.f i)) :=
  local_rim_structure g B nd legal (.of_trapped trap max) last apart

theorem maximal_rim_saturated (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (trap : Trapped e p) (max : MaximumAt g p) (last : p.getLast?=some (B.f 0))
    (apart : ∀ a, p.head?=some a → e (B.f 0) a=false) :
    ∀ i, Uses p (B.f i) (g.mate (B.f i)) :=
  (maximal_rim_structure g B nd legal trap max last apart).1

private theorem flip_reach {p q : List α} (r : Reach e p q) : Reach e p.reverse q.reverse := by
  induction r with
  | start => exact .start
  | right _ step ih => exact .left ih (by simpa using step)
  | left _ step ih => simpa using Reach.right ih step

private theorem flip_trap {p : List α} (trap : Trapped e p) : Trapped e p.reverse := by
  intro q r
  have reach : Reach e p q.reverse := by simpa using flip_reach r
  have h := trap q.reverse reach
  exact ⟨by simpa using h.2,h.1⟩

private theorem flip_max {p : List α} (max : MaximumAt g p) : MaximumAt g p.reverse := by
  intro q r
  have reach : Reach e p q.reverse := by simpa using flip_reach r
  simpa [matchCount_reverse] using max _ reach

private theorem ends_separate {p : List α} (nd : p.Nodup) (size : 2≤p.length)
    {a z} (head : p.head?=some a) (last : p.getLast?=some z) : a≠z := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp head
  cases l with
  | nil => simp at size
  | cons b t =>
    have h : (b::t).getLast?=some z := by simpa using last
    have hz : z ∈ b::t := List.mem_of_getLast? h
    intro eqv
    exact (List.nodup_cons.mp nd).1 (eqv ▸ hz)

open private CubicTrap.PentEscape.listing CubicTrap.PentEscape.mem_frameRim from PentEscapeFrame

theorem local_full_right (g : Frame α ι e) {p : List α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (st : StableTwo g p)
    {a z} (head : p.head?=some a) (last : p.getLast?=some z) (sep : a≠z) (apart : e z a=false) :
    g.block a ≠ g.block z ∧ ∀ y, g.block y = g.block z → Uses p y (g.mate y) := by
  let B := frameRim g z
  have base : B.f 0 = z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have h := local_rim_structure g B nd legal st (by simpa only [base] using last)
    (by intro b hb; rw [Option.some.inj (hb.symm.trans head),base,apart])
  constructor
  · intro same
    obtain ⟨i,hi⟩ := (CubicTrap.PentEscape.mem_frameRim g z a).mpr same
    change B.f i=a at hi
    have nz : i≠0 := fun hi0 => sep (hi.symm.trans (hi0 ▸ base))
    exact h.2 i nz (.inl (head.trans (congrArg some hi.symm)))
  · intro y eqv
    obtain ⟨i,hi⟩ := (CubicTrap.PentEscape.mem_frameRim g z y).mpr eqv
    exact hi ▸ h.1 i

/-- Two distinct fully matched endpoint blocks are forced at a maximum in
every trapped component whose support has an edge to the omitted set. -/
theorem maximal_two_saturated (g : Frame α ι e) {p : List α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (size : 2 ≤ p.length)
    (trap : Trapped e p) (max : MaximumAt g p) {c h : α} (inc : c∈p) (out : h∉p)
    (boundary : e c h=true) {a z} (head : p.head?=some a) (last : p.getLast?=some z) :
    g.block a ≠ g.block z ∧ ∀ y, g.block y = g.block a ∨ g.block y = g.block z → Uses p y (g.mate y) := by
  have apart : e z a=false := by
    apply Bool.eq_false_iff.mpr
    intro ax
    obtain ⟨q,_,_,rot,tip⟩ := closed_expose_bounded legal head last ax inc
    exact out ((reach_perm rot.reach).mem_iff.mp (present_end trap rot.reach tip boundary))
  have sep := ends_separate nd size head last
  have r := local_full_right g nd legal (.of_trapped trap max) head last sep apart
  have apart' : e a z=false := Bool.eq_false_iff.mpr (fun adj => by have := g.symm _ _ adj; simp_all)
  have reverse := local_full_right g (List.nodup_reverse.mpr nd)
    (List.chain'_reverse.mpr (legal.imp (fun _ _ ab => g.symm _ _ ab))) (.of_trapped (flip_trap trap) (flip_max max))
    (by simpa using last) (by simpa using head) sep.symm apart'
  refine ⟨r.1,fun y hy => hy.elim (fun h => ?_) (r.2 y)⟩
  simpa only [Uses,reverse_edges] using reverse.2 y h

theorem reachable_maximum (g : Frame α ι e) (p : List α) :
    ∃ q, Reach e p q ∧ MaximumAt g q := by
  classical
  let all := p.permutations.toFinset.filter (Reach e p)
  have mem (r : List α) : r∈all ↔ Reach e p r := by
    simp only [all,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun h => ⟨reach_perm h,h⟩⟩
  obtain ⟨q,memq,best⟩ := all.exists_max_image (matchCount g.mate) ⟨p,(mem p).mpr .start⟩
  have rq := (mem q).mp memq
  exact ⟨q,rq,fun r qr => best r ((mem r).mpr (tailReach rq qr))⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.maximal_rim_saturated

#print axioms CubicTrap.PentagonFactor.maximal_two_saturated
#print axioms CubicTrap.PentagonFactor.reachable_maximum
