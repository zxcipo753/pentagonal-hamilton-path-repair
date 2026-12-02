import FourSwitches

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
open private CubicTrap.ExchangeGeometry.candidate_unique from TipCatalogue
open private target_flip outside_flip from ChordRepresentatives
variable {α : Type} {e : α → α → Bool}

/-- The rooted paths reached by a single exchange that actually leaves the
initial component (as opposed to a set of representative components). -/
def OutsideTargets (e : α → α → Bool) (p : List α) (r z : α) : Set (List α) :=
  {q | q∈RootedTargets (fun x y => e x y=true) p r z ∧ ¬∃ n, UpTo e n p q}

private theorem hinge_fiber {p q t : List α} {r z a b c y : α} (f : Fork p q z a b c y)
    (sym : ∀ u v,e u v=true → e v u=true) (sub : Subcubic e)
    (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z)
    (qo : q∈OutsideTargets e p r z) (qy : q.getLast?=some y)
    (to' : t∈OutsideTargets e p r z) (via : Via p t z a) :
    ∃ v, t.getLast? = some v ∧ Nonempty (Fork p t z a b c v) := by
  obtain ⟨qr,oq⟩ := qo
  obtain ⟨tr,ot⟩ := to'
  obtain ⟨pq,lq,qh,_⟩ := qr
  obtain ⟨pt,lt,th,_⟩ := tr
  obtain ⟨b',c',v,tv,⟨g⟩⟩ := via
  obtain rfl := unique_second f g sym sub nd pq pt lp lq lt ph pz qh qy th tv oq ot
  have nr : b≠r := by
    rintro rfl
    obtain ⟨n,_,m⟩ := tip_root_middle sym nd pq lq ph pz qh f.distinct
      (by simpa only [add_assoc] using f.oldEdges) (by simpa only [add_assoc] using f.newEdges)
      (uses_legal sym lq (by simp [Uses,f.newEdges])) (uses_legal sym lq (by simp [Uses,f.newEdges]))
    exact oq ⟨n,m⟩
  obtain rfl := unique_third f g sym sub nd pq pt lp lq lt ph pz nr
  exact ⟨v,tv,⟨g⟩⟩

private theorem erase_bound [DecidableEq α] (L : List α) {b : α} (len : L.length≤3) (mem : b∈L) :
    (L.toFinset.erase b).card≤2 := by
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr mem)]
  have card := List.toFinset_card_le L
  omega

private theorem fiber_size [DecidableEq α] {p : List α} {r z : α}
    (sym : ∀ u v,e u v=true → e v u=true) (sub : Subcubic e)
    (N : α → List α) (nb : ∀ u v,v∈N u ↔ e u v=true) (deg : ∀ u,(N u).length≤3)
    (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true)) (ph : p.head?=some r)
    (pz : p.getLast?=some z) (a : α) (S : Finset (List α))
    (good : ∀ t∈S,t∈OutsideTargets e p r z ∧ Via p t z a) : S.card≤2 := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨q,hq⟩ := empty
    obtain ⟨qo,b,c,y,qy,⟨f⟩⟩ := good q hq
    have fit (t : List α) (ht : t∈S) := hinge_fiber f sym sub nd lp ph pz qo qy (good t ht).1 (good t ht).2
    let T := (N c).toFinset.erase b
    have lim : T.card ≤ 2 := erase_bound (N c) (deg c)
      ((nb c b).mpr (sym _ _ (uses_legal sym qo.1.2.1 (by simp [Uses,f.newEdges]))))
    let send (t : List α) := t.getLast?.getD r
    apply le_trans (Finset.card_le_card_of_injOn send (t:=T) ?_ ?_) lim
    · intro t ht
      obtain ⟨v,tv,⟨g⟩⟩ := fit t ht
      have ne : v≠b := by
        have d := g.distinct
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
        exact Ne.symm d.2.2.1.2
      have vmem : v∈N c := (nb c v).mpr (uses_legal sym lp (by simp [Uses,g.oldEdges]))
      simpa [send,tv,T] using (Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr vmem⟩ : v∈T)
    · intro t ht u hu eqv
      obtain ⟨v,tv,⟨g⟩⟩ := fit t ht
      obtain ⟨w,uw,⟨j⟩⟩ := fit u hu
      obtain rfl : v=w := by simpa [send,tv,uw] using eqv
      have tp := (good t ht).1.1
      have up := (good u hu).1.1
      exact CubicTrap.ExchangeGeometry.candidate_unique nd tp.1 up.1 tp.2.2.1 up.2.2.1
        g.oldEdges j.oldEdges g.newEdges j.newEdges
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

theorem rooted_four_actual [DecidableEq α]
    (sym : ∀ u v,e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u,e u u=false)
    (tri : ∀ u v w,e u v=true → e v w=true → ¬e w u=true)
    (N : α → List α) (nb : ∀ u v,v∈N u ↔ e u v=true) (deg : ∀ u,(N u).length≤3)
    {p : List α} {r z back : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z) (pred : Uses p z back) :
    (OutsideTargets e p r z).Finite ∧ (OutsideTargets e p r z).ncard ≤ 4 := by
  classical
  let A := (N z).toFinset.erase back
  have small : A.card≤2 := erase_bound _ (deg z) ((nb _ _).mpr (uses_legal sym lp pred))
  let bins (a : α) := p.permutations.toFinset.filter (fun q => q∈OutsideTargets e p r z ∧ Via p q z a)
  have size (a) : (bins a).card≤2 :=
    fiber_size sym sub N nb deg nd lp ph pz a (bins a) (fun t h => (Finset.mem_filter.mp h).2)
  let total := A.biUnion bins
  have bound : total.card≤4 := calc
    total.card ≤ ∑ a∈A,(bins a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a∈A,2 := Finset.sum_le_sum (fun a _ => size a)
    _ ≤ 4 := by simp; omega
  have incl : OutsideTargets e p r z ⊆ (↑total : Set _) := by
    intro t ht
    obtain ⟨a,adj,ne,w⟩ := select_chord sym ir tri nd lp ph pz ht.1 pred
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr ((nb _ _).mpr adj)⟩,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ht.1.1.symm),ht,w⟩⟩
  exact ⟨total.finite_toSet.subset incl,(Set.ncard_le_ncard incl total.finite_toSet).trans
    (by simpa using bound)⟩

/-- Count all distinct targets leaving the component, with each target
oriented from its retained endpoint. These are direct exchanges, before
identifying the states that become equivalent by a post-exchange rotation. -/
theorem eight_actual_targets [DecidableEq α]
    (sym : ∀ u v,e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u,e u u=false)
    (tri : ∀ u v w,e u v=true → e v w=true → ¬e w u=true)
    (sq : SquareFree (fun x y => e x y=true))
    (N : α → List α) (nb : ∀ u v,v∈N u ↔ e u v=true) (deg : ∀ u,(N u).length≤3)
    {p : List α} {a b u v : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (pa : p.head?=some a) (pb : p.getLast?=some b) (ab : a≠b)
    (left : Uses p a u) (right : Uses p b v) :
    let U := OutsideTargets e p a b ∪ OutsideTargets e p b a
    U.Finite ∧ U.ncard≤8 ∧ ∀ q c d, q.head?=some c → q.getLast?=some d → c≠d → p.Perm q →
      q.Chain' (fun x y => e x y=true) → AtMost 2 p q → (¬∃ n, UpTo e n p q) →
      q∈U ∨ q.reverse∈U := by
  have fa := rooted_four_actual sym sub ir tri N nb deg nd lp pa pb right
  have fb := rooted_four_actual sym sub ir tri N nb deg (List.nodup_reverse.mpr nd)
    (List.chain'_reverse.mpr (lp.imp (fun _ _ h => sym _ _ h))) (by simpa only [List.head?_reverse] using pb)
    (by simpa only [List.getLast?_reverse] using pa) (by simpa only [Uses,reverse_edges] using left)
  have eqv : OutsideTargets e p.reverse b a=OutsideTargets e p b a := by
    ext t
    exact and_congr target_flip outside_flip
  rw [eqv] at fb
  refine ⟨fa.1.union fb.1,(Set.ncard_union_le ..).trans (Nat.add_le_add fa.2 fb.2),?_⟩
  intro q c d qc qd cd pm legal cost out
  rcases (component_escape_catalogue sym sub ir tri sq N nb deg nd lp pa pb ab left right).2.2
    q c d qc qd cd pm legal cost out with (h|h)|(h|h)
  · exact .inl (.inl ⟨h,out⟩)
  · exact .inl (.inr ⟨h,out⟩)
  · exact .inr (.inl ⟨h,fun ⟨n,m⟩ => out ⟨n,m.flip_target⟩⟩)
  · exact .inr (.inr ⟨h,fun ⟨n,m⟩ => out ⟨n,m.flip_target⟩⟩)

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.eight_actual_targets
