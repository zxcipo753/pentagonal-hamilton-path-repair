import HoleDecision
import SwitchSimulation
import SwitchUnit

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
variable {α β : Type} {K : α → α → Bool} {μ : Sym2 α → Option β}

/-- Labels distinguish edges of a matching. -/
structure MarkSystem (K : α → α → Bool) (μ : Sym2 α → Option β) : Prop where
  symmetric : ∀ a b,K a b=true → K b a=true
  loopless : ∀ v,K v v=false
  edge : ∀ x y i, μ s(x,y)=some i → K x y=true
  matching : ∀ x y z i j, μ s(x,y)=some i → μ s(x,z)=some j → i=j
  unique : ∀ f g i, μ f=some i → μ g=some i → f=g

def LabelUsed (μ : Sym2 α → Option β) (p : List α) (i : β) : Prop :=
  ∃ f, f∈edges p ∧ μ f=some i

private theorem cheaper {a b q : List α} {ch cut : Sym2 α} {k : ℕ}
    (ab : a.Perm b) (bq : b.Perm q) (nq : q.Nodup) (src : ch∈edges a)
    (balance : edges b+{ch}=edges q+{cut}) (budget : AtMost k a b) : AtMost k a q := by
  classical
  apply (budget_iff_insertions (ab.trans bq).length_eq).mpr
  apply (Multiset.card_le_card (show edges q-edges a ≤ edges b-edges a from ?_)).trans
    ((budget_iff_insertions ab.length_eq).mp budget)
  rw [Multiset.le_iff_count]
  intro f
  simp only [Multiset.count_sub]
  by_cases fc : f=ch
  · subst f
    have low := Multiset.count_pos.mpr src
    have high := Multiset.nodup_iff_count_le_one.mp (edges_nodup nq) ch
    omega
  · have h := congrArg (Multiset.count f) balance
    simp [Multiset.count_add,Multiset.count_singleton,fc,Ne.symm fc] at h
    omega

private theorem putRight (sys : MarkSystem K μ) {a b : List α} {k i z u}
    (keep : Covers μ a) (ab : a.Perm b) (nd : b.Nodup)
    (legal : b.Chain' (fun x y => K x y=true)) (span : ∀ v,v∈b)
    (budget : AtMost k a b) (last : b.getLast?=some z)
    (missing : ¬LabelUsed μ b i) (label : μ s(z,u)=some i) :
    ∃ q, q.head?=b.head? ∧ Rotations K 1 b q ∧ Rotations K 1 q b ∧
      AtMost k a q ∧ ∀ j,LabelUsed μ q j ↔ LabelUsed μ b j ∨ i=j := by
  classical
  have zu := sys.edge _ _ _ label
  have ne : u≠z := by rintro rfl; rw [sys.loopless] at zu; contradiction
  obtain ⟨y,q,pv⟩ := pivot_at last (span u) ne zu
  have newMark : μ s(u,z)=some i := by rwa [Sym2.eq_swap]
  have oldCut := CubicTrap.SwitchGeometry.pivot_used pv
  have cutBlank : μ s(u,y)=none := by
    cases lab : μ s(u,y) with
    | none => rfl
    | some j =>
      have eqv := sys.matching _ _ _ _ _ newMark lab
      exact (missing ⟨_,oldCut,eqv ▸ lab⟩).elim
  let rr : Rooted K b q := Relation.ReflTransGen.single pv.move
  have bq := (reach_perm rr.reach).symm
  have source := keep s(u,z) (by simp [newMark])
  refine ⟨q,rr.head,.right .start pv.move,.right .start (pv.inverse sys.symmetric legal).move,
    cheaper ab bq (bq.nodup_iff.mp nd) source pv.balance budget,?_⟩
  intro j
  let cut := s(u,y)
  let ch := s(u,z)
  have bal := pv.balance
  have added : ch∈edges q := by
    have mem : ch ∈ edges b+{ch} := by simp
    rw [bal] at mem
    rcases Multiset.mem_add.mp mem with good|bad
    · exact good
    · have same := Multiset.mem_singleton.mp bad
      have diff : μ ch≠μ cut := by rw [newMark,cutBlank]; simp
      exact (diff (congrArg μ same)).elim
  constructor
  · rintro ⟨f,mem,tag⟩
    have inBoth : f ∈ edges q + {cut} := Multiset.mem_add.mpr (.inl mem)
    rw [←bal] at inBoth
    rcases Multiset.mem_add.mp inBoth with old|other
    · exact .inl ⟨f,old,tag⟩
    · have eqv := Multiset.mem_singleton.mp other
      exact .inr (Option.some.inj (newMark.symm.trans (eqv ▸ tag)))
  · rintro (⟨f,mem,lab⟩|rfl)
    · have all : f ∈ edges b+{ch} := Multiset.mem_add.mpr (.inl mem)
      rw [bal] at all
      rcases Multiset.mem_add.mp all with okay|bad
      · exact ⟨_,okay,lab⟩
      · have eqv := Multiset.mem_singleton.mp bad
        rw [eqv,cutBlank] at lab
        contradiction
    · exact ⟨_,added,newMark⟩


private theorem flipCost {a b : List α} {k} : AtMost k a b.reverse ↔ AtMost k a b := by
  simp only [AtMost,reverse_edges]

private theorem putLeft (sys : MarkSystem K μ) {a b : List α} {k i x u}
    (keep : Covers μ a) (ab : a.Perm b) (nd : b.Nodup)
    (legal : b.Chain' (fun x y => K x y=true)) (span : ∀ v,v∈b)
    (budget : AtMost k a b) (first : b.head?=some x)
    (missing : ¬LabelUsed μ b i) (label : μ s(x,u)=some i) :
    ∃ q, Rotations K 1 b q ∧ Rotations K 1 q b ∧
      AtMost k a q ∧ ∀ j,LabelUsed μ q j ↔ LabelUsed μ b j ∨ i=j := by
  have law := List.chain'_reverse.mpr (legal.imp (fun u v => sys.symmetric u v))
  obtain ⟨q,_,fwd,back,cost,sig⟩ := putRight sys keep (ab.trans (List.reverse_perm _).symm)
    (List.nodup_reverse.mpr nd) law (fun v => List.mem_reverse.mpr (span v))
    (flipCost.mpr budget) (by simpa only [List.getLast?_reverse] using first)
    (by simpa only [LabelUsed,reverse_edges] using missing) label
  refine ⟨q.reverse,by simpa only [List.reverse_reverse] using SwitchGeometry.reverse_run fwd,
    by simpa only [List.reverse_reverse] using SwitchGeometry.reverse_run back,flipCost.mpr cost,?_⟩
  simpa only [LabelUsed,reverse_edges] using sig

private theorem putOptional (sys : MarkSystem K μ) {a b : List α} {k z}
    (keep : Covers μ a) (ab : a.Perm b) (nd : b.Nodup)
    (legal : b.Chain' (fun x y => K x y=true)) (span : ∀ v,v∈b)
    (budget : AtMost k a b) (last : b.getLast?=some z) (r : Option β)
    (missing : ∀ i,r=some i → ¬LabelUsed μ b i) (inc : ∀ i,r=some i → ∃ u,μ s(z,u)=some i) :
    ∃ q, q.head?=b.head? ∧ Rotations K r.toList.length b q ∧ Rotations K r.toList.length q b ∧
      AtMost k a q ∧ ∀ j,LabelUsed μ q j ↔ LabelUsed μ b j ∨ r=some j := by
  cases r with
  | none => exact ⟨b,rfl,.start,.start,budget,by simp⟩
  | some i =>
    obtain ⟨u,label⟩ := inc i rfl
    obtain ⟨q,h,f,r,c,s⟩ := putRight sys keep ab nd legal span budget last (missing i rfl) label
    exact ⟨q,h,f,r,c,by simpa using s⟩

/-- Normalize an arbitrary terminal assignment. The resulting same-support
exchange retains every marked edge at the original cost bound. A single
ordinary rotation then drops a mark if the initial target had any cap. -/
theorem normalize_assigned (sys : MarkSystem K μ) {a b : List α} {k x z l r}
    (keep : Covers μ a) (ab : a.Perm b) (nd : b.Nodup)
    (legal : b.Chain' (fun x y => K x y=true)) (span : ∀ v,v∈b)
    (cost : AtMost k a b) (first : b.head?=some x) (last : b.getLast?=some z)
    (asgn : Assigned μ b x z l r) :
    ∃ c, a.Perm c ∧ c.Chain' (fun x y => K x y=true) ∧ AtMost k a c ∧ Covers μ c ∧
      Rotations K (l.toList.length+r.toList.length) c b ∧
      ((l.isSome || r.isSome)=true → ∃ d, Rotations K 1 c d ∧ ¬Covers μ d) := by
  classical
  obtain ⟨all,diff,li,ri⟩ := asgn
  have missR (i) (eqv : r=some i) : ¬LabelUsed μ b i := (all i).mpr (.inr eqv)
  obtain ⟨q,hq,bq,qb,cq,sq⟩ := putOptional sys keep ab nd legal span cost last r missR ri
  have perm := (reach_perm bq.reach).symm
  have n := perm.nodup_iff.mp nd
  have lg := reach_path sys.symmetric legal bq.reach
  have covers_of {p : List α} (present : ∀ j,LabelUsed μ p j) : Covers μ p := by
    intro f mf
    cases lab : μ f with
    | none => simp [lab] at mf
    | some j =>
      obtain ⟨g,mem,used⟩ := present j
      exact sys.unique f g j lab used ▸ mem
  cases l with
  | none =>
    have covered : Covers μ q := covers_of fun i => by
      apply (sq i).mpr
      by_cases old : LabelUsed μ b i
      · exact .inl old
      · have which := (all i).mp old
        exact .inr (by simpa using which)
    refine ⟨q,ab.trans perm,lg,cq,covered,by simpa using qb,?_⟩
    cases r with
    | none => simp
    | some i =>
      intro _
      refine ⟨b,qb,fun cb => ?_⟩
      obtain ⟨u,lab⟩ := ri i rfl
      exact missR i rfl ⟨_,cb _ (by simp [lab]),lab⟩
  | some j =>
    have absent : ¬LabelUsed μ q j := by
      intro yes
      exact ((sq j).mp yes).elim ((all j).mpr (.inl rfl)) (diff j rfl)
    obtain ⟨u,lab⟩ := li j rfl
    obtain ⟨c,qc,cq',cc,sc⟩ := putLeft sys keep (ab.trans perm) n lg
      (fun v => perm.mem_iff.mp (span v)) cq (hq.trans first) absent lab
    have allC : Covers μ c := covers_of fun i => by
      apply (sc i).mpr
      by_cases prev : LabelUsed μ b i
      · exact .inl ((sq i).mpr (.inl prev))
      · rcases (all i).mp prev with w|w
        · exact .inr (Option.some.inj w)
        · exact .inl ((sq i).mpr (.inr w))
    refine ⟨c,(ab.trans perm).trans (reach_perm qc.reach).symm,reach_path sys.symmetric lg qc.reach,
      cc,allC,cq'.trans qb,fun _ => ⟨q,cq',fun keepq => ?_⟩⟩
    exact absent ⟨_,keepq _ (by simp [lab]),lab⟩

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.normalize_assigned
