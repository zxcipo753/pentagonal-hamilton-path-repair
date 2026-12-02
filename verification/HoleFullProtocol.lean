import HoleHamilton
import HoleTerminalSwap

namespace CubicTrap.HoleSubdivision
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private edges_map from SharpEscape
variable {α β : Type} {μ : Sym2 α → Option β}

theorem old_occurs (p : List α) (a : α) : Sum.inl a ∈ expand μ p ↔ a∈p := by
  have eqv : a∈project (expand μ p) ↔ a∈p := by rw [project_expand]
  refine Iff.trans ?_ eqv
  constructor
  · intro mem
    exact List.mem_filterMap.mpr ⟨Sum.inl a,mem,rfl⟩
  · intro mem
    obtain ⟨t,ht,eqv⟩ := List.mem_filterMap.mp mem
    cases t with
    | inl x => exact (Option.some.inj eqv) ▸ ht
    | inr => contradiction

theorem expand_nodup (unique : ∀ f g i, μ f=some i → μ g=some i → f=g) :
    ∀ {p : List α}, p.Nodup → (expand μ p).Nodup := by
  rintro (_|⟨x,_|⟨y,t⟩⟩) nd
  · exact List.nodup_nil
  · simp [expand]
  · have old := List.nodup_cons.mp nd
    have nth := expand_nodup unique old.2
    have no : Sum.inl x ∉ expand μ (y::t) := fun hx => old.1 ((old_occurs _ _).mp hx)
    change (Sum.inl x :: (link μ x y ++ expand μ (y::t))).Nodup
    cases lab : μ s(x,y) with
    | none => simpa [link,lab] using List.nodup_cons.mpr ⟨no,nth⟩
    | some m =>
      have absent : Sum.inr m ∉ expand μ (y::t) := by
        intro inside
        obtain ⟨f,mem,mf⟩ := (tag_occurs _ _).mp inside
        obtain rfl := unique f s(x,y) m mf lab
        exact old.1 (uses_mem mem)
      simpa [link,lab] using List.nodup_cons.mpr
        ⟨(show Sum.inl x ∉ (Sum.inr m :: expand μ (y::t)) by simp [no]),
          List.nodup_cons.mpr ⟨absent,nth⟩⟩
termination_by p => p.length

private theorem same_marked {p q : List α} (np : p.Nodup) (nq : q.Nodup)
    (pc : Covers μ p) (qc : Covers μ q) : marked μ (edges p)=marked μ (edges q) := by
  classical
  apply Multiset.ext.mpr
  intro f
  by_cases h : (μ f).isSome=true
  · have one {r : List α} (nr : r.Nodup) (rc : Covers μ r) : (marked μ (edges r)).count f=1 :=
      Multiset.count_eq_one_of_mem ((edges_nodup nr).filter _) (Multiset.mem_filter.mpr ⟨rc _ h,h⟩)
    rw [one np pc,one nq qc]
  · simp [marked,Multiset.count_filter,h]

private theorem map_budget {σ τ : Type} {p q : List σ} {k} (f : σ → τ)
    (cost : AtMost k p q) : AtMost k (p.map f) (q.map f) := by
  obtain ⟨c,d,a,hp,hq,hd,ha⟩ := cost
  refine ⟨c.map (Sym2.map f),d.map (Sym2.map f),a.map (Sym2.map f),?_,?_,by simpa,by simpa⟩
  · rw [edges_map,hp,Multiset.map_add]
  · rw [edges_map,hq,Multiset.map_add]

namespace HoleGraph
variable {V : Type} (G : SimpleGraph V) (h : V)
open private between_pair from HoleGraph
open private from_mark from HoleCoverage
open scoped Classical

theorem expand_legal {p : List (Old G h)} (legal : p.Chain' (fun a b => core G h a b=true)) :
    (expand (mark G h) p).Chain' (fun a b => raw G h a b=true) := by
  induction p with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => simp [expand]
    | cons y t =>
      have ⟨arc,tail⟩ := List.chain'_cons.mp legal
      obtain ⟨r,hr⟩ : ∃ r, expand (mark G h) (y::t)=Sum.inl y::r := by cases t <;> exact ⟨_,rfl⟩
      have nxt := hr ▸ ih tail
      change (Sum.inl x :: (link (mark G h) x y ++ expand (mark G h) (y::t))).Chain' _
      rw [hr]
      cases lab : mark G h s(x,y) with
      | none =>
        have f : mark G h s(y,x)=none := by rwa [Sym2.eq_swap]
        rw [show link (mark G h) x y = [] by simp [link,lab]]
        exact List.chain'_cons.mpr ⟨chord_lift G h x y arc f,nxt⟩
      | some m =>
        have info := (between_pair G h x y m).mp (from_mark G h lab)
        rw [show link (mark G h) x y=[Sum.inr m] by simp [link,lab]]
        exact List.chain'_cons.mpr
          ⟨(show raw G h (.inl x) (.inr m)=true from decide_eq_true info.2.1),
           List.chain'_cons.mpr ⟨(show raw G h (.inr m) (.inl y)=true from decide_eq_true info.2.2.symm),nxt⟩⟩

private theorem raw_iff (a b : Tag (Old G h) (New G h)) :
    raw G h a b=true ↔ G.Adj (vertex G h a) (vertex G h b) := by
  classical exact decide_eq_true_iff

/-- The initial and final rotations use the ordinary graph. The intermediate
orderings have identical support, and the exchange uses at most k edges. -/
def ExchangeRepair (k : ℕ) (p : List V) : Prop :=
  ∃ a b : List V, Reach (edge G) p a ∧ a.Perm b ∧ AtMost k a b ∧
    b.Chain' G.Adj ∧ HamiltonRepair G h b

/-- Sufficient criterion for the exact one-exchange protocol, stated on
the suppressed core: keep all marks in a Hamilton ordering attainable by
one k-exchange; then lose one under subsequent arbitrary two-ended rotations.
Loss during the preceding rotations gives an earlier repair as well. -/
theorem core_exchange_repairs [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5 ≤ G.egirth)
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => raw G h a b=true)) (span : ∀ t,t∈p)
    {x z : Old G h} (first : p.head?=some (.inl x)) (last : p.getLast?=some (.inl z))
    {a b q : List (Old G h)} {k : ℕ} (before : Reach (core G h) (project p) a)
    (perm : (project p).Perm b) (lb : b.Chain' (fun x y => core G h x y=true))
    (cost : AtMost k a b) (kept : Covers (mark G h) b)
    (after : Reach (core G h) b q) (miss : ¬Covers (mark G h) q) :
    ExchangeRepair G h k (p.map (vertex G h)) := by
  have recoverP := recover (model G h large) nd legal first last
  have all := covers_of_tags (p:=project p) (unique_mark G h cubic)
    (fun i => by rw [recoverP]; exact span (.inr i))
  have oldNd : (project p).Nodup := by
    apply List.Nodup.filterMap _ nd
    intro a b c ha hb
    cases a <;> cases b <;> simp_all [old?]
  have bn := perm.nodup_iff.mp oldNd
  have disj := core_replay oldNd all (loopless G h) (chord_lift G h) before
  rw [recoverP] at disj
  rcases disj with ⟨path,allA⟩|early
  · have sig := same_marked ((reach_perm before).nodup_iff.mpr oldNd) bn allA kept
    have exchange := expand_budget (mark G h) sig cost
    have bn' := expand_nodup (unique_mark G h cubic) bn
    have bl := expand_legal G h lb
    have allB (v : Tag (Old G h) (New G h)) : v ∈ expand (mark G h) b := by
      cases v with
      | inl c =>
        apply (old_occurs b c).mpr
        exact perm.mem_iff.mp ((old_occurs (project p) c).mp (by rw [recoverP]; exact span _))
      | inr m =>
        obtain ⟨f,_,label⟩ := (tag_occurs (project p) m).mp (by rw [recoverP]; exact span _)
        exact (tag_occurs b m).mpr ⟨f,kept _ (by simp [label]),label⟩
    have paths := reach_perm path
    have eqv : (expand (mark G h) a).Perm (expand (mark G h) b) :=
      (List.perm_ext_iff_of_nodup (paths.nodup_iff.mpr nd) bn').mpr
        (fun v => ⟨fun _ => allB v,fun _ => paths.mem_iff.mpr (span v)⟩)
    have endpos := first_missing_mark bn kept (loopless G h) (chord_lift G h) after miss
    exact ⟨_,_,map_run G h path,eqv.map _,map_budget _ exchange,
      (List.chain'_map _).mpr (bl.imp (fun _ _ ab => (raw_iff G h ..).mp ab)),
      exposed_repairs G h bn' bl allB endpos⟩
  · have actual := exposed_repairs G h nd legal span early
    exact ⟨p.map (vertex G h),p.map (vertex G h),.start,.refl _,⟨edges (p.map (vertex G h)),0,0,by simp,by simp,by simp,by simp⟩,
      (List.chain'_map _).mpr (legal.imp (fun _ _ ab => (raw_iff G h ..).mp ab)),actual⟩

end HoleGraph
end CubicTrap.HoleSubdivision
#print axioms CubicTrap.HoleSubdivision.HoleGraph.core_exchange_repairs
