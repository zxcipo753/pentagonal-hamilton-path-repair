import AlternatingTip
import Mathlib.Data.Multiset.UnionInter

namespace CubicTrap.ExchangeGeometry
open PosaExchange SharpRepair
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity
open private edge_legal pair_legal from PentDifference

variable {α : Type} [DecidableEq α]

/-- Enumerate nonbacktracking walks of a specified length from the tip.
`back` is its predecessor. The lists contain the new vertices in order. -/
def localWalks (neighbors : α → List α) : ℕ → α → α → List (List α)
  | 0, _, _ => [[]]
  | k+1, back, x =>
    ((neighbors x).erase back).flatMap fun y => (localWalks neighbors k x y).map (y::·)

private theorem flat_budget {β γ : Type} (s : List β) (f : β → List γ) (k : ℕ)
    (bound : ∀ x ∈ s, (f x).length ≤ k) : (s.flatMap f).length ≤ s.length*k := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (by simp)
    have b := ih (fun y mem => bound y (List.mem_cons_of_mem _ mem))
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] using
      (show (f x).length + (xs.flatMap f).length ≤ xs.length*k+k by omega)

theorem localWalks_length (neighbors : α → List α)
    (sym : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (cubic : ∀ x, (neighbors x).length ≤ 3) (k back x) (adj : back ∈ neighbors x) :
    (localWalks neighbors k back x).length ≤ 2^k := by
  induction k generalizing back x with
  | zero => simp [localWalks]
  | succ k ih =>
    simp only [localWalks]
    apply le_trans (flat_budget _ _ (2^k) ?_)
    · rw [List.length_erase_of_mem adj,pow_succ,Nat.mul_comm (2^k)]
      exact Nat.mul_le_mul_right _ (by have h := cubic x; omega)
    · intro y mem
      simp only [List.length_map]
      exact ih x y (sym x y ((List.erase_sublist).subset mem))

private theorem append_step (neighbors : α → List α) {k back x y tail}
    (h : y ∈ neighbors x) (ne : y ≠ back) (next : tail ∈ localWalks neighbors k x y) :
    y::tail ∈ localWalks neighbors (k+1) back x := by
  exact List.mem_flatMap.mpr ⟨y,(List.mem_erase_of_ne ne).mpr h,List.mem_map.mpr ⟨tail,next,rfl⟩⟩

/-- The same oriented four-step candidate controls both deleted edges and
both inserted edges. At most sixteen candidates are inspected per tip of a
subcubic host; a surviving candidate gives at most one undirected path. -/
theorem tip_exchange_catalogue {E : α → α → Prop} (sym : Symmetric E)
    (noLoop : ∀ x, ¬ E x x) (noTriangle : ∀ a b c, E a b → E b c → ¬ E c a)
    (neighbors : α → List α) (nb : ∀ x t, t ∈ neighbors x ↔ E x t)
    (cubic : ∀ x, (neighbors x).length ≤ 3)
    {p q : List α} {r z y back : α} (perm : p.Perm q) (nd : q.Nodup)
    (pLegal : p.Chain' E) (qLegal : q.Chain' E) (pred : s(z,back) ∈ edges p)
    (oldEnds : endBag p = {r}+{z}) (newEnds : endBag q = {r}+{y}) (moved : z ≠ y)
    (budget : AtMost 2 p q) (two : ¬ AtMost 1 p q) :
    (localWalks neighbors 4 back z).length ≤ 16 ∧
    ∃ (a b c : α) (common : Multiset (Sym2 α)), [a,b,c,y] ∈ localWalks neighbors 4 back z ∧
      [z,a,b,c,y].Nodup ∧ edges p = common + ({s(a,b)}+{s(c,y)}) ∧
      edges q = common + ({s(z,a)}+{s(b,c)}) := by
  have edge := pair_legal sym (edge_legal pLegal pred)
  refine ⟨localWalks_length neighbors (fun x y h => (nb _ _).mpr (sym ((nb _ _).mp h)))
    cubic 4 back z ((nb _ _).mpr edge),?_⟩
  obtain ⟨a,b,c,K,distinct,za,ab,bc,cy,pr,qr⟩ :=
    tip_exchange_four sym noLoop noTriangle perm pLegal qLegal oldEnds newEnds moved budget two
  have ds := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at ds
  have first : a ≠ back := by
    rintro rfl
    rw [pr] at pred
    rcases Multiset.mem_add.mp pred with inn|cut
    · have nodup := PentagonFactor.edges_nodup nd
      rw [qr] at nodup
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp nodup).2.2 inn (by simp)
    · simp only [Multiset.mem_add,Multiset.mem_singleton,Sym2.eq_iff] at cut
      rcases cut with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> simp_all
  refine ⟨a,b,c,K,?_,distinct,pr,qr⟩
  apply append_step neighbors ((nb _ _).mpr za) first
  apply append_step neighbors ((nb _ _).mpr ab) (Ne.symm ds.1.2.1)
  apply append_step neighbors ((nb _ _).mpr bc) (Ne.symm ds.2.1.2.1)
  exact append_step neighbors ((nb _ _).mpr cy) (Ne.symm ds.2.2.1.2) (by simp [localWalks])

/-- Orient the target away from the retained endpoint so that reversal
does not double the catalogue. -/
def RootedTargets (E : α → α → Prop) (p : List α) (r z : α) : Set (List α) :=
  {q | p.Perm q ∧ q.Chain' E ∧ q.head?=some r ∧
    (∃ y, q.getLast?=some y ∧ z≠y) ∧ AtMost 2 p q ∧ ¬AtMost 1 p q}

omit [DecidableEq α] in
private theorem candidate_unique {p q t : List α} {z a b c y r : α} {k k' : Multiset (Sym2 α)}
    (nd : p.Nodup) (sq : p.Perm q) (st : p.Perm t) (hq : q.head?=some r) (ht : t.head?=some r)
    (p1 : edges p=k + ({s(a,b)}+{s(c,y)})) (p2 : edges p=k' + ({s(a,b)}+{s(c,y)}))
    (q1 : edges q=k + ({s(z,a)}+{s(b,c)})) (q2 : edges t=k' + ({s(z,a)}+{s(b,c)})) :
    q=t := by
  have eq := add_right_cancel (p1.symm.trans p2)
  exact CubicTrap.PentagonFactor.list_of_edges (sq.nodup_iff.mp nd) (st.nodup_iff.mp nd)
    (sq.symm.trans st) (hq.trans ht.symm) (by rw [q1,q2,eq])

/-- A fixed retained end allows at most sixteen genuinely two-edge
targets. This counts actual undirected simple paths (one orientation each). -/
theorem rooted_targets_le_sixteen {E : α → α → Prop} (sym : Symmetric E)
    (noLoop : ∀ x, ¬ E x x) (noTriangle : ∀ a b c, E a b → E b c → ¬ E c a)
    (neighbors : α → List α) (nb : ∀ x t, t ∈ neighbors x ↔ E x t)
    (cubic : ∀ x, (neighbors x).length ≤ 3) {p : List α} {r z back : α}
    (nd : p.Nodup) (legal : p.Chain' E) (pred : s(z,back) ∈ edges p)
    (ends : endBag p = {r}+{z}) : Nat.card (RootedTargets E p r z) ≤ 16 := by
  classical
  let T := RootedTargets E p r z
  let L := localWalks neighbors 4 back z
  have cert (q : T) : ∃ (w : List α), w ∈ L ∧ ∃ (a b c y : α) (K : Multiset (Sym2 α)),
      w = [a,b,c,y] ∧ edges p=K+({s(a,b)}+{s(c,y)}) ∧ edges q.val=K+({s(z,a)}+{s(b,c)}) := by
    obtain ⟨perm,ql,head,⟨y,last,move⟩,budget,two⟩ := q.property
    have en : endBag q.val = {r}+{y} := by simp [endBag,head,last]
    obtain ⟨_,a,b,c,K,mem,_,h1,h2⟩ := tip_exchange_catalogue sym noLoop noTriangle
      neighbors nb cubic perm (perm.nodup_iff.mp nd) legal ql pred ends en move budget two
    exact ⟨_,mem,a,b,c,y,K,rfl,h1,h2⟩
  choose f hf witness using cert
  let code (q : T) : L.toFinset := ⟨f q,List.mem_toFinset.mpr (hf q)⟩
  have inj : Function.Injective code := by
    intro q t same
    have eqv : f q=f t := congrArg Subtype.val same
    obtain ⟨a,b,c,y,K,qw,pq,qq⟩ := witness q
    obtain ⟨a',b',c',y',J,tw,pt,tt⟩ := witness t
    rw [qw,tw] at eqv
    simp only [List.cons.injEq,and_true] at eqv
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eqv
    apply Subtype.ext
    exact candidate_unique nd q.property.1 t.property.1 q.property.2.2.1 t.property.2.2.1 pq pt qq tt
  have size := Nat.card_le_card_of_injective code inj
  have hc : Nat.card {x // x ∈ L.toFinset} = L.toFinset.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc] at size
  have edge := pair_legal sym (edge_legal legal pred)
  exact size.trans ((List.toFinset_card_le L).trans
    (localWalks_length neighbors (fun x y h => (nb _ _).mpr (sym ((nb _ _).mp h)))
      cubic 4 back z ((nb _ _).mpr edge)))

end CubicTrap.ExchangeGeometry
#print axioms CubicTrap.ExchangeGeometry.tip_exchange_catalogue
#print axioms CubicTrap.ExchangeGeometry.rooted_targets_le_sixteen
