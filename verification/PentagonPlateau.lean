import PentMatchingMove

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

/-- One constant-score rotation preserves every matching edge. It moves the
active endpoint within the same pentagon and leaves the opposite end fixed. -/
theorem neutral_right (g : Frame α ι e) {p q : List α} (legal : p.Chain' (fun x y => e x y = true))
    (rot : q ∈ rightMoves e p) (score : matchCount g.mate p = matchCount g.mate q) :
    matchingEdges g.mate p = matchingEdges g.mate q ∧ p.head? = q.head? ∧
    p.getLast?.map g.block = q.getLast?.map g.block := by
  obtain ⟨same,eqv|⟨_,z,y,hz,hy,_⟩⟩ := right_change rot
  · subst q; exact ⟨rfl,rfl,rfl⟩
  have tri := right_trichotomy g legal rot hz hy
  rcases tri with ⟨bl,ma⟩|⟨_,gain⟩|⟨_,loss⟩
  · exact ⟨ma,same,by rw [hz,hy]; exact congrArg some bl⟩
  · have h := congrArg Multiset.card gain
    simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at h
    omega
  · have h := congrArg Multiset.card loss
    simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at h
    omega

/-- Every step keeps the number of matching edges unchanged. -/
inductive Neutral (g : Frame α ι e) (p : List α) : List α → Prop where
  | start : Neutral g p p
  | right {q r} : Neutral g p q → r ∈ rightMoves e q →
      matchCount g.mate q = matchCount g.mate r → Neutral g p r
  | left {q r} : Neutral g p q → r ∈ rightMoves e q.reverse →
      matchCount g.mate q = matchCount g.mate r.reverse → Neutral g p r.reverse

theorem Neutral.reach {g : Frame α ι e} {p q : List α} (h : Neutral g p q) : Reach e p q := by
  induction h with
  | start => exact .start
  | right _ step _ ih => exact .right ih step
  | left _ step _ ih => exact .left ih step

theorem Neutral.signature {g : Frame α ι e} {p q : List α} (h : Neutral g p q)
    (legal : p.Chain' (fun x y => e x y = true)) :
    matchingEdges g.mate p = matchingEdges g.mate q ∧ p.head?.map g.block = q.head?.map g.block ∧
    p.getLast?.map g.block = q.getLast?.map g.block := by
  induction h with
  | start => exact ⟨rfl,rfl,rfl⟩
  | right prior step score ih =>
    obtain ⟨a,b,c⟩ := neutral_right g (reach_path g.symm legal prior.reach) step score
    exact ⟨ih.1.trans a,ih.2.1.trans (congrArg _ b),ih.2.2.trans c⟩
  | left prior step score ih =>
    have lr := reach_path g.symm legal prior.reach
    have ll := List.chain'_reverse.mpr (lr.imp (fun _ _ v => g.symm _ _ v))
    obtain ⟨a,b,c⟩ := neutral_right g ll step (by simpa only [matchCount_reverse] using score)
    simp only [matching_reverse,List.head?_reverse,List.getLast?_reverse] at a b c ⊢
    exact ⟨ih.1.trans a,ih.2.1.trans c,ih.2.2.trans (congrArg _ b)⟩

private def tip (g : Frame α ι e) (v : Option α) : Fin 5 :=
  (v.map (fun x => (g.coord x).2)).getD 0

private theorem recover {g : Frame α ι e} {a b : Option α}
    (h : a.map g.block = b.map g.block) (t : tip g a = tip g b) : a=b := by
  cases a with
  | none => cases b <;> simp_all
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      simp only [Option.map_some,Option.some.injEq] at h ⊢
      exact g.coord.injective (Prod.ext (Option.some.inj h) t)

private theorem inj_ends (g : Frame α ι e) {p : List α} (pn : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) :
    Function.Injective (fun q : {q : List α // Neutral g p q} =>
      (tip g q.val.head?, tip g q.val.getLast?)) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ eqv
  have sa := ha.signature legal
  have sb := hb.signature legal
  have pa := reach_perm ha.reach
  have pb := reach_perm hb.reach
  apply Subtype.ext
  apply path_rigidity g (pa.nodup_iff.mpr pn) (pb.nodup_iff.mpr pn)
    (reach_path g.symm legal ha.reach) (reach_path g.symm legal hb.reach) (pa.trans pb.symm)
  · exact recover (sa.2.1.symm.trans sb.2.1) (congrArg Prod.fst eqv)
  · exact recover (sa.2.2.symm.trans sb.2.2) (congrArg Prod.snd eqv)
  · exact sa.1.symm.trans sb.1

/-- The bound 25 is independent of the graph order and of the path length. -/
theorem neutral_count (g : Frame α ι e) {p : List α} (pn : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) :
    Nat.card {q : List α // Neutral g p q} ≤ 25 := by
  have hinj := inj_ends g pn legal
  simpa using Nat.card_le_card_of_injective _ hinj

/-- In one endpoint block, the used matching and the prescribed first vertex
admit at most five oriented simple paths on a fixed support. -/
theorem rooted_fiber_count (g : Frame α ι e) (p : List α)
    (root : α) (b : ι) (m : Multiset (Sym2 α)) :
    Nat.card {q : List α // q.Perm p ∧ q.Nodup ∧ q.Chain' (fun x y => e x y = true) ∧
      q.head? = some root ∧ q.getLast?.map g.block = some b ∧ matchingEdges g.mate q = m} ≤ 5 := by
  classical
  let Fiber := {q : List α // q.Perm p ∧ q.Nodup ∧ q.Chain' (fun x y => e x y = true) ∧
      q.head? = some root ∧ q.getLast?.map g.block = some b ∧ matchingEdges g.mate q = m}
  have inj : Function.Injective (fun q : Fiber => tip g q.val.getLast?) := by
    rintro ⟨a,pa,na,la,ha,ba,ma⟩ ⟨c,pc,nc,lc,hc,bc,mc⟩ pos
    exact Subtype.ext (path_rigidity g na nc la lc (pa.trans pc.symm) (ha.trans hc.symm)
      (recover (ba.trans bc.symm) pos) (ma.trans mc.symm))
  simpa [Fiber] using Nat.card_le_card_of_injective _ inj

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.neutral_count

#print axioms CubicTrap.PentagonFactor.rooted_fiber_count
