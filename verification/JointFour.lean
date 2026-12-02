import JointGap
import PentCore

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape MateForms
open private gap_pivot from GapTurn
open private impossible_end from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- Only the matching edge at port 1 joins the two blocks. -/
theorem joint_separation (g : Frame α ι e) (A B : Rim e g.mate)
    (simple : g.simplePorts) (a : ∀i,g.block (A.f i)=g.block (A.f 1))
    (b : ∀i,g.block (B.f i)=g.block (B.f 1)) (cross : g.mate (A.f 1)=B.f 1) :
    (∀i j,B.f i≠A.f j) ∧ (∀i,B.f i≠g.mate (A.f 3)) := by
  have diff := g.outside (A.f 1)
  constructor
  · intro i j eqv
    exact diff ((congrArg g.block cross).trans ((b i).symm.trans ((congrArg g.block eqv).trans (a j))))
  · intro i eqv
    exact (by decide : (3:Fin 5)≠1) (A.f.injective (simple (A.f 3) (A.f 1) (a 3)
      ((congrArg g.block eqv).symm.trans ((b i).trans (congrArg g.block cross).symm))))

private theorem safe_four_turn (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠h)
    (h1 : g.mate (B.f 1)=h)
    (only : ∀t, IsEnd P (B.f t) ↔ t=4) (pat : Pattern g B P 11 true true) :
    ∃Q, Rotations e 1 P Q ∧ (∀v,Uses Q v (g.mate v) → Uses P v (g.mate v)) ∧
      Uses Q (B.f 3) (g.mate (B.f 3)) ∧ (IsEnd Q (B.f 1) ∨ ThroughMate g B Q) := by
  have all (t) : B.f t∈P := (sup _).mpr (fun eqv => B.external 1 t (h1.trans eqv.symm))
  have sep {i j : Fin 5} (ne : i≠j) : B.f i≠B.f j := fun eqv => ne (B.f.injective eqv)
  obtain ⟨Q,y,m,eY,old,bal⟩ := gap_pivot ((only 4).mpr rfl)
    (all 0) (sep (by decide : (0:Fin 5)≠4)) ((B.adj 4 _).mpr (.inr (.inl rfl)))
  have carry {v} (used : Uses Q v (g.mate v)) : Uses P v (g.mate v) := by
    have h : s(v,g.mate v)∈edges Q+{s(B.f 0,y)} := Multiset.mem_add.mpr (.inl used)
    rw [←bal] at h
    rcases Multiset.mem_add.mp h with old|fresh
    · exact old
    · rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp fresh) with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact (B.external 0 4 h).elim
      · exact (B.external 4 0 h).elim
  have rim01 : Uses P (B.f 0) (B.f 1) := (pat.1 0).mpr (by decide)
  have ext0 : Uses P (B.f 0) (g.mate (B.f 0)) := (pat.2 0).mpr (by decide)
  have options := neighbors_of_two nd (B.external 0 1).symm rim01 ext0 old
  have y3 : B.f 3≠y := options.elim (fun z => z ▸ sep (by decide : (3:Fin 5)≠1))
    (fun z => z ▸ (B.external 0 3).symm)
  have on3 := ((outside_turn (v:=B.f 3) (reach_perm m.reach) nd bal
    (sep (by decide : (3:Fin 5)≠0)) (sep (by decide : (3:Fin 5)≠4)) y3).1 _).mp
    ((pat.2 3).mpr (by decide))
  refine ⟨Q,m,fun _ => carry,on3,?_⟩
  rcases options with rfl|rfl
  · exact .inl eY
  · right
    have perm := reach_perm m.reach
    have ndq := perm.nodup_iff.mpr nd
    have su (v) := perm.mem_iff.trans (sup v)
    have unaffected (i : Fin 5) (n0 : i≠0) (n4 : i≠4) := outside_turn (v:=B.f i) perm nd bal
      (sep n0) (sep n4) (B.external 0 i).symm
    have rim_keep (i j : Fin 5) (prior : s(B.f i,B.f j)∈edges P+{s(B.f 0,B.f 4)}) :
        Uses Q (B.f i) (B.f j) := by
      rw [bal] at prior
      apply (Multiset.mem_add.mp prior).resolve_right
      intro f
      rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp f) with ⟨_,h⟩|⟨h,_⟩
      · exact B.external 0 j h.symm
      · exact B.external 0 i h.symm
    have r01 := rim_keep 0 1 (Multiset.mem_add.mpr (.inl rim01))
    have r34 := rim_keep 3 4 (Multiset.mem_add.mpr (.inl ((pat.1 3).mpr (by decide))))
    have r04 := rim_keep 0 4 (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl)))
    have no_ends (i : Fin 5) : ¬IsEnd Q (B.f i) := by
      by_cases n0 : i=0
      · subst i
        exact impossible_end ndq (sep (by decide : (1:Fin 5)≠4)) r01 r04
      by_cases n4 : i=4
      · subst i
        exact impossible_end ndq (sep (by decide : (3:Fin 5)≠0)) (uses_symm r34) (uses_symm r04)
      exact fun tip => n4 ((only i).mp ((unaffected i n0 n4).2.mpr tip))
    exact ⟨no_ends,no_end_shape g B ndq (reach_path g.symm lg m.reach) su
      (fun i => perm.mem_iff.mpr (all i)) (fun u => (su _).mp (uses_mem_right u) h1)
      (fun u => (by decide : external true true 4≠true) ((pat.2 4).mp (carry u)))
      (((unaffected 3 (by decide) (by decide)).1 _).mp ((pat.2 3).mpr (by decide))) no_ends⟩

/-- A protected run is recorded as two runs of length at most one. The far
matching edge remains present at every ordering and the whole matching
support can only shrink. -/
def JointStages (g : Frame α ι e) (B : Rim e g.mate) (P Q : List α) : Prop :=
  ∃ T n k, n≤1 ∧ k≤1 ∧ Rotations e n P T ∧ Rotations e k T Q ∧
    Uses P (B.f 3) (g.mate (B.f 3)) ∧
    Uses T (B.f 3) (g.mate (B.f 3)) ∧
    Uses Q (B.f 3) (g.mate (B.f 3)) ∧
    (∀v, Uses T v (g.mate v) → Uses P v (g.mate v)) ∧
    (∀v, Uses Q v (g.mate v) → Uses T v (g.mate v))

theorem JointStages.flatten {g : Frame α ι e} {B : Rim e g.mate} {P Q : List α}
    (s : JointStages g B P Q) : (∃n≤2,Rotations e n P Q) ∧
    (∀v, Uses Q v (g.mate v) → Uses P v (g.mate v)) := by
  obtain ⟨_,a,b,bb,cc,m,r,_,_,_,fp,fq⟩ := s
  exact ⟨⟨a+b,by omega,m.trans r⟩,fun v u => fp v (fq v u)⟩

/-- At most two two-ended rotations expose a neighbour of the omitted vertex
or leave both its block and its partner's block in their specified through
orders. Every visited ordering has a subset of the input matching edges
and continues to use the other far matching edge at the mate. -/
theorem joint_four_stages (g : Frame α ι e) (A B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠A.f 1)
    (m1 : g.mate (B.f 1)=A.f 1)
    (off : ¬Uses P (A.f 4) (g.mate (A.f 4)))
    (casesB : ThroughMate g B P ∨ ((∀t, IsEnd P (B.f t) ↔ t=4) ∧ Pattern g B P 11 true true))
    (disjoint : ∀i j,B.f i≠A.f j) (distant : ∀i,B.f i≠g.mate (A.f 3)) :
    ∃Q, JointStages g B P Q ∧
      (IsEnd Q (B.f 1) ∨ IsEnd Q (A.f 0) ∨ IsEnd Q (A.f 2) ∨
        (ThroughHole g A Q ∧ ThroughMate g B Q)) := by
  have input3 : Uses P (B.f 3) (g.mate (B.f 3)) :=
    casesB.elim (fun b => (b.2.2 3).mpr (by decide)) (fun b => (b.2.2 3).mpr (by decide))
  have finish {n T} (small : n≤1) (m : Rotations e n P T)
      (carry : ∀v, Uses T v (g.mate v) → Uses P v (g.mate v)) (b : ThroughMate g B T) :
      ∃Q, JointStages g B P Q ∧
        (IsEnd Q (B.f 1) ∨ IsEnd Q (A.f 0) ∨ IsEnd Q (A.f 2) ∨
          (ThroughHole g A Q ∧ ThroughMate g B Q)) := by
    have pm := reach_perm m.reach
    have su (v) := pm.mem_iff.trans (sup v)
    obtain ⟨k,sz,Q,run,bq,kept,tip⟩ := joint_gap_finish g A B (pm.nodup_iff.mpr nd)
      (reach_path g.symm lg m.reach) (fun i ne => (su _).mpr (fun e => ne (A.f.injective e)))
      (fun u => (su _).mp u rfl) (fun u => off (carry _ u)) b disjoint distant
    refine ⟨Q,⟨T,n,k,small,sz,m,run,input3,(b.2.2 3).mpr (by decide),
      (bq.2.2 3).mpr (by decide),carry,kept⟩,.inr ?_⟩
    exact tip.imp_right (Or.imp_right (fun a => ⟨a,bq⟩))
  rcases casesB with b|⟨only,pattern⟩
  · exact finish (n:=0) (by decide) .start (fun _ u => u) b
  · obtain ⟨T,m,kept,on3,done|b⟩ := safe_four_turn g B nd lg sup m1 only pattern
    · exact ⟨T,⟨T,1,0,by decide,by decide,m,.start,input3,on3,on3,kept,fun _ u => u⟩,.inl done⟩
    · exact finish (by decide) m kept b

theorem joint_four_normalize (g : Frame α ι e) (A B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true)) (sup : ∀v,v∈P ↔ v≠A.f 1)
    (m1 : g.mate (B.f 1)=A.f 1)
    (off : ¬Uses P (A.f 4) (g.mate (A.f 4)))
    (casesB : ThroughMate g B P ∨ ((∀t, IsEnd P (B.f t) ↔ t=4) ∧ Pattern g B P 11 true true))
    (disjoint : ∀i j,B.f i≠A.f j) (distant : ∀i,B.f i≠g.mate (A.f 3)) :
    ∃n≤2, ∃Q, Rotations e n P Q ∧ (∀v, Uses Q v (g.mate v) → Uses P v (g.mate v)) ∧
      (IsEnd Q (B.f 1) ∨ IsEnd Q (A.f 0) ∨ IsEnd Q (A.f 2) ∨
        (ThroughHole g A Q ∧ ThroughMate g B Q)) := by
  obtain ⟨Q,s,out⟩ := joint_four_stages g A B nd lg sup m1 off casesB disjoint distant
  obtain ⟨⟨n,bd,run⟩,kept⟩ := s.flatten
  exact ⟨n,bd,Q,run,kept,out⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.joint_separation
#print axioms CubicTrap.PentagonFactor.joint_four_stages
#print axioms CubicTrap.PentagonFactor.joint_four_normalize
