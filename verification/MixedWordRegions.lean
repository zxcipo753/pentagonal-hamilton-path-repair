import WordDynamics
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes HaarPentagon
variable {α ι : Type} {e : α→α→Bool}
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- Forty oriented port words, listed lexicographically with the desired
exit numbered 0. Indices do not encode the order of physical rotations. -/
def stateWord : Fin 40 → Order := ![
  ⟨0,1,2,3,4⟩, ⟨0,1,3,2,4⟩, ⟨0,1,3,4,2⟩, ⟨0,1,4,3,2⟩, ⟨0,4,1,2,3⟩,
  ⟨0,4,2,1,3⟩, ⟨0,4,2,3,1⟩, ⟨0,4,3,2,1⟩, ⟨1,0,2,3,4⟩, ⟨1,0,3,2,4⟩,
  ⟨1,0,3,4,2⟩, ⟨1,0,4,3,2⟩, ⟨1,2,0,4,3⟩, ⟨1,2,3,4,0⟩, ⟨1,2,4,0,3⟩,
  ⟨1,2,4,3,0⟩, ⟨2,1,0,4,3⟩, ⟨2,1,3,4,0⟩, ⟨2,1,4,0,3⟩, ⟨2,1,4,3,0⟩,
  ⟨2,3,0,1,4⟩, ⟨2,3,0,4,1⟩, ⟨2,3,1,0,4⟩, ⟨2,3,4,0,1⟩, ⟨3,2,0,1,4⟩,
  ⟨3,2,0,4,1⟩, ⟨3,2,1,0,4⟩, ⟨3,2,4,0,1⟩, ⟨3,4,0,1,2⟩, ⟨3,4,1,0,2⟩,
  ⟨3,4,1,2,0⟩, ⟨3,4,2,1,0⟩, ⟨4,0,1,2,3⟩, ⟨4,0,2,1,3⟩, ⟨4,0,2,3,1⟩,
  ⟨4,0,3,2,1⟩, ⟨4,3,0,1,2⟩, ⟨4,3,1,0,2⟩, ⟨4,3,1,2,0⟩, ⟨4,3,2,1,0⟩]
def region : Fin 40 → Fin 4 := ![
  1, 2, 2, 3, 3, 2, 2, 1, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 3, 3,
  3, 3, 0, 0, 3, 3, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3]
private def parentWord : Fin 40 → Fin 40 := ![
  0, 1, 1, 3, 32, 6, 1, 0, 8, 9, 10, 3, 12, 11, 14, 15, 16, 17, 19, 30,
  24, 20, 22, 23, 29, 24, 26, 27, 28, 3, 29, 31, 39, 33, 34, 35, 36, 37, 38, 13]
private def rankWord : Fin 40 → ℕ := ![
  0, 0, 1, 0, 5, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 4, 3,
  3, 4, 0, 0, 2, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 0, 0, 0, 0, 3]
private def representative : Fin 4 → Fin 40 := ![0,0,1,3]
instance (a b : Order) : Decidable (WordStep a b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem index_injective : Function.Injective stateWord := by decide
private theorem index_exists : ∀k a b c z : Port, let s : Order:=⟨k,a,b,c,z⟩
    s.valid=true → ∃i, stateWord i=s := by decide

private theorem eligible_iff : ∀i, let s:=stateWord i
    exitMask s.k (s.a,s.b) (s.c,s.z) 0=true ↔ region i=0 := by decide

theorem region_sizes : ∀r : Fin 4,(Finset.univ.filter (fun i => region i=r)).card=(![20,2,4,14] : Fin 4 → ℕ) r := by decide

private theorem same_region : ∀i j,region i≠0 → region j≠0 → WordStep (stateWord i) (stateWord j) →
    region i=region j := by decide

private theorem to_parent : ∀i, region i≠0 → i≠representative (region i) →
    region (parentWord i)=region i ∧ rankWord (parentWord i)<rankWord i ∧
    WordStep (stateWord i) (stateWord (parentWord i)) ∧ WordStep (stateWord (parentWord i)) (stateWord i) := by decide

/-- Every vertex of a bad region is connected to its stated representative
inside the abstract graph, in both directions. -/
theorem region_connected (i : Fin 40) (bad : region i≠0) :
    let R := fun a b => region a=region i ∧ region b=region i ∧ WordStep (stateWord a) (stateWord b)
    Relation.ReflTransGen R i (representative (region i)) ∧
      Relation.ReflTransGen R (representative (region i)) i := by
  dsimp only
  by_cases endpt : i=representative (region i)
  · rw [←endpt]
    exact ⟨.refl,.refl⟩
  · obtain ⟨zone,lower,mv,rev⟩ := to_parent i bad endpt
    obtain ⟨forward,backward⟩ := region_connected (parentWord i) (zone ▸ bad)
    rw [zone] at forward backward
    exact ⟨(Relation.ReflTransGen.single ⟨rfl,zone,mv⟩).trans forward,backward.tail ⟨zone,rfl,rev⟩⟩
termination_by rankWord i

def anchored (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop) (P : List α) : Prop :=
    G P ∧ (∃z,P.getLast?=some (C.f z)) ∧ ∀i,Uses P (C.f i) (g.mate (C.f i))

/-- If no visited word has the requested local exit, all visits lie in the
same one of the three bad regions, even when the moving end changes. -/
theorem mixed_exit_or_region (g : Frame α ι e) (C : Rim e g.mate) (G : List α → Prop) {P : List α}
    (nd : P.Nodup) (legal : EdgeChain e P) (start : anchored g C G P) :
    let R:= GuardedTurns e (anchored g C G) P
    (∃Q i,R Q ∧ portOrder C Q=wordOf (stateWord i) ∧ region i=0 ∧ MateAccess g Q (C.f 0)) ∨
    (∃r : Fin 4,r≠0 ∧ ∀Q,R Q → ∃i,region i=r ∧ portOrder C Q=wordOf (stateWord i)) := by
  dsimp only
  classical
  let R:=GuardedTurns e (anchored g C G) P
  have code {Q} (h : R Q) (present : anchored g C G Q) :
      ∃i,WordShape g C Q (stateWord i) ∧ Q.getLast?=some (C.f (stateWord i).z) := by
    obtain ⟨z,tip⟩:=present.2.1
    obtain ⟨s,hs,same⟩:=arbitrary_word_shape g C ((reach_perm h.reach).nodup_iff.mpr nd)
      (reach_path g.symm legal h.reach) tip present.2.2
    obtain ⟨k,a,b,c,endz⟩:=s
    obtain ⟨i,eqv⟩:=index_exists k a b c endz hs.1
    exact ⟨i,eqv.symm ▸ hs,by simpa [eqv,same] using tip⟩
  by_cases yes : ∃Q i,R Q ∧ portOrder C Q=wordOf (stateWord i) ∧ region i=0 ∧ MateAccess g Q (C.f 0)
  · exact .inl yes
  right
  have no {Q i} (r : R Q) (hs : WordShape g C Q (stateWord i)) : region i≠0 := by
    intro k
    exact yes ⟨_,i,r,word_order g C ((reach_perm r.reach).nodup_iff.mpr nd) hs,k,
      word_exit g C (reach_path g.symm legal r.reach) hs 0 ((eligible_iff i).mpr k)⟩
  obtain ⟨i,startShape,lastP⟩:=code .refl start
  refine ⟨region i,no .refl startShape,?_⟩
  intro Q h
  suffices ∃j,region j=region i ∧ WordShape g C Q (stateWord j) ∧ Q.getLast?=some (C.f (stateWord j).z) by
    obtain ⟨j,same,shape,_⟩:=this
    exact ⟨j,same,word_order g C ((reach_perm h.reach).nodup_iff.mpr nd) shape⟩
  induction h with
  | refl => exact ⟨_,rfl,startShape,lastP⟩
  | @tail U V prev step ih =>
    obtain ⟨j,same,shape,tail⟩:=ih
    have full : R V := prev.tail step
    obtain ⟨k,shapeV,lastV⟩:=code full step.2
    have mv:=word_step g C ((reach_perm (GuardedTurns.reach prev)).nodup_iff.mpr nd) shape shapeV tail lastV step.1
    exact ⟨k,(same_region j k (no prev shape) (no full shapeV) mv).symm.trans same,shapeV,lastV⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.mixed_exit_or_region
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.region_connected
