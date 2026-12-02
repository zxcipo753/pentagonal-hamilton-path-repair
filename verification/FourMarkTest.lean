import CoreFourChoices
import SealedSwitch
import PentSaturation

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange Alternating SharpRepair SwitchGeometry PentagonFactor
open private CubicTrap.PentagonFactor.ends_separate CubicTrap.PentagonFactor.flip_reach from PentSaturation
open private suppress_map from HoleOriginal
open private project_nodup from HoleCoverage
variable {V : Type} (G : SimpleGraph V) (h : V)

private theorem distinct_tips {α : Type} {a : List α} (two : 2≤a.length) (nd : a.Nodup) :
    ∃ x z u v, a.head?=some x ∧ a.getLast?=some z ∧ x≠z ∧ Uses a x u ∧ Uses a z v := by
  have head {b : List α} (n : 2≤b.length) : ∃ x u, b.head?=some x ∧ Uses b x u := by
    cases b with
    | nil => simp at n
    | cons x t => cases t with
      | nil => simp at n
      | cons v t => exact ⟨x,v,rfl,by simp [Uses,edges]⟩
  obtain ⟨x,u,hx,xu⟩ := head two
  obtain ⟨z,v,hz,zv⟩ := head (by simpa using two : 2≤a.reverse.length)
  rw [List.head?_reverse] at hz
  exact ⟨x,z,u,v,hx,hz,CubicTrap.PentagonFactor.ends_separate nd two hx hz,xu,
    by simpa only [Uses,reverse_edges] using zv⟩

private theorem drops_of_upto {α β : Type} {K : α → α → Bool} {μ : Sym2 α → Option β}
    {a b : List α} {n} (step : UpTo K n a b) (goal : Drops K μ b) : Drops K μ a := by
  obtain ⟨w,run,miss⟩ := goal
  rcases step with direct|flipped
  · exact ⟨w,tailReach direct.reach run,miss⟩
  · exact ⟨w.reverse,tailReach flipped.reach (CubicTrap.PentagonFactor.flip_reach run),
      fun full => miss (covers_reverse.mp full)⟩

/-- A table for all sealed core orders; each entry consists of at most four
actual sealed exchanges. A successful test only has to discover a lost mark
in the initial component or in one represented component at a reachable order. -/
def FourTest (K : α → α → Bool) (μ : Sym2 α → Option β)
    (table : List α → Finset (List α)) (s : List α) : Prop :=
  Drops K μ s ∨ ∃ a, Reach K s a ∧ Covers μ a ∧ ∃ b∈table a, Drops K μ b

def Entry (K : α → α → Bool) (μ : Sym2 α → Option β) (a : List α) (S : Finset (List α)) :=
  S.card≤4 ∧ (∀ b∈S, a.Perm b ∧ b.Chain' (fun u v => K u v=true) ∧ AtMost 2 a b ∧
    Covers μ b ∧ ¬∃ n, UpTo K n a b) ∧
    ∀ b x z, b.head?=some x → b.getLast?=some z → x≠z → a.Perm b →
      b.Chain' (fun u v => K u v=true) → AtMost 2 a b → Covers μ b →
      (∃ n,UpTo K n a b) ∨ ∃ t∈S, ∃ n≤1, UpTo K n t b

theorem core_four_test [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) :
    ∃ table : List (Old G h) → Finset (List (Old G h)),
      (∀ a, a.Nodup → a.Chain' (fun u v => core G h u v=true) → Covers (mark G h) a →
        Entry (core G h) (mark G h) a (table a)) ∧
      ∀ s, s.Nodup → s.Chain' (fun u v => core G h u v=true) → Covers (mark G h) s →
        (SealedTest (core G h) (mark G h) 2 s ↔ FourTest (core G h) (mark G h) table s) := by
  classical
  have one := marked_card G h cub large
  have marked : Nonempty {f // (mark G h f).isSome=true} :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card {f // (mark G h f).isSome=true})).1
  obtain ⟨⟨f,mf⟩⟩ := marked
  have long {a} (full : Covers (mark G h) a) : 2≤a.length := by
    have use := full f mf
    cases a with
    | nil => simp [edges] at use
    | cons x t => cases t with
      | nil => simp [edges] at use
      | cons y v => simp
  let Valid (a : List (Old G h)) := a.Nodup ∧ a.Chain' (fun u v => core G h u v=true) ∧ Covers (mark G h) a
  have make (a : List (Old G h)) (valid : Valid a) :
      ∃ S, Entry (core G h) (mark G h) a S := by
    obtain ⟨x,z,u,v,fx,lz,xz,xu,zv⟩ := distinct_tips (long valid.2.2) valid.1
    exact sealed_core_four G h cub large valid.1 valid.2.1 valid.2.2 fx lz xz xu zv
  let table (a : List (Old G h)) := if w : Valid a then (make a w).choose else ∅
  have entries (a : List (Old G h)) (w : Valid a) : Entry (core G h) (mark G h) a (table a) := by
    simpa only [table,dif_pos w] using (make a w).choose_spec
  refine ⟨table,(fun a nd lg full => entries a ⟨nd,lg,full⟩),?_⟩
  intro s nd legal keep
  have good {a} (run : Reach (core G h) s a) (full : Covers (mark G h) a) : Valid a :=
    ⟨(reach_perm run).nodup_iff.mpr nd,reach_path (fun u v uv => by
      simpa [core,Sym2.eq_swap,G.adj_comm] using uv) legal run,full⟩
  constructor
  · rintro ⟨a,b,run,fa,perm,lb,co,fb,hit⟩
    have w := good run fa
    obtain ⟨x,z,_,_,fx,lz,ne,_,_⟩ := distinct_tips (long fb) (perm.nodup_iff.mp w.1)
    rcases (entries a w).2.2 b x z fx lz ne perm lb co fb with ⟨n,move⟩|⟨t,mem,n,_,move⟩
    · obtain ⟨t,r,hf⟩ := drops_of_upto move hit
      exact .inl ⟨t,tailReach run r,hf⟩
    · exact .inr ⟨a,run,fa,t,mem,drops_of_upto move hit⟩
  · rintro (hit|⟨a,run,fa,b,mem,hit⟩)
    · exact ⟨s,s,.start,keep,.refl _,legal,⟨edges s,0,0,by simp,by simp,by simp,by simp⟩,keep,hit⟩
    · obtain ⟨pm,lb,co,fb,_⟩ := (entries a (good run fa)).2.1 b mem
      exact ⟨a,b,run,fa,pm,lb,co,fb,hit⟩

/-- In the original graph, one table works for every prescribed path with
this hole, including both orientations, at exchange budget two. -/
theorem original_four_test [Fintype V] [DecidableRel G.Adj] (cub : ∀v,G.degree v=3)
    (large : 5≤G.egirth) :
    ∃ table : List (Old G h) → Finset (List (Old G h)),
      (∀ a, a.Nodup → a.Chain' (fun u v => core G h u v=true) → Covers (mark G h) a →
        Entry (core G h) (mark G h) a (table a)) ∧
      ∀ (p : List V) (x z : V), p.Nodup → p.Chain' G.Adj → (∀ v,v∈p ↔ v≠h) →
        p.head?=some x → p.getLast?=some z → ¬G.Adj h x → ¬G.Adj h z →
        (ExchangeRepair G h 2 p ↔ FourTest (core G h) (mark G h) table (suppressedOrder G h p)) := by
  obtain ⟨tab,all,iff⟩ := core_four_test G h cub large
  refine ⟨tab,all,?_⟩
  intro p x z nd lg sup fx lz away far
  rw [original_protocol_iff_sealed G h cub large nd lg sup fx lz away far]
  obtain ⟨w,rfl⟩ := encode_path G h p (fun m => (sup h).mp m rfl)
  rw [suppress_map]
  have nw := nd.of_map _
  have lw : w.Chain' (fun a b => raw G h a b=true) := ((List.chain'_map _).mp lg).imp
    (fun _ _ uv => by unfold raw; simpa only [decide_eq_true_eq] using uv)
  have span (v : Tag (Old G h) (New G h)) : v∈w := by
    obtain ⟨u,m,eqv⟩ := List.mem_map.mp ((sup _).mpr (vertex_ne G h v))
    exact vertex_inj G h eqv ▸ m
  have ne : w≠[] := by rintro rfl; simp at fx
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have sx : vertex G h s=x := by rw [List.head?_map,hs] at fx; exact Option.some.inj fx
  have tz : vertex G h t=z := by rw [List.getLast?_map,ht] at lz; exact Option.some.inj lz
  cases s with
  | inr i => exact (away (sx ▸ i.property)).elim
  | inl a =>
    cases t with
    | inr i => exact (far (tz ▸ i.property)).elim
    | inl b =>
      have recov := recover (model G h large) nw lw hs ht
      apply iff _ (project_nodup _ nw) (cap_normal_form G h large nw lw (span (.inl a))).2
      exact covers_of_tags (unique_mark G h cub) (fun i => by rw [recov]; exact span _)

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.original_four_test
