import DoubleShortcut
import StripWitness
import Structure

/-! On every host in the lower-bound family the preceding paper supplies a
different deficient-one trapped path with a certified two-edge repair. -/
namespace PosaExchange
open CubicTrap CubicTrap.SharpRepair CubicTrap.TwoExchange Posa

private theorem change_budget {α : Type} {p q : List α} {k : ℕ}
    (d a : Multiset (Sym2 α)) (bal : edges p + a = edges q + d)
    (hd : d.card ≤ k) (ha : a.card ≤ k) : AtMost k p q := by
  classical
  let i := edges p ⊓ edges q
  refine ⟨i,edges p - i, edges q - i,?_,?_,?_,?_⟩
  · exact (add_tsub_cancel_of_le inf_le_left).symm
  · exact (add_tsub_cancel_of_le inf_le_right).symm
  · apply (Multiset.card_le_card ?_).trans hd
    apply tsub_le_iff_left.mpr
    apply Multiset.le_iff_count.mpr
    intro u
    have he := congrArg (Multiset.count u) bal
    simp only [Multiset.count_add] at he
    simp only [i,Multiset.count_add,Multiset.inf_eq_inter,Multiset.count_inter]
    omega
  · apply (Multiset.card_le_card ?_).trans ha
    apply tsub_le_iff_left.mpr
    apply Multiset.le_iff_count.mpr
    intro u
    have he := congrArg (Multiset.count u) bal
    simp only [Multiset.count_add] at he
    simp only [i,Multiset.count_add,Multiset.inf_eq_inter,Multiset.count_inter]
    omega

def HasTwoRepair (m : ℕ) : Prop :=
    ∃ p q r : List (V m), ∃ v : V m,
      p.Nodup ∧ p.Chain' (fun x y => adj x y = true) ∧ p.length+1 = 6*m ∧
      Trapped adj p ∧ Reach adj p q ∧ q.Perm r ∧ AtMost 2 q r ∧
      (v :: r).Nodup ∧ (v :: r).Chain' (fun x y => adj x y = true) ∧ ∀ x, x ∈ v :: r

private theorem prior_repair (s : ℕ) : HasTwoRepair (6*s+20) := by
  have hrot := ten_rotations s
  obtain ⟨hnd,hc,_,hcard,ht⟩ := sharpCounterexample s
  obtain ⟨hnd',hc',hall⟩ := hamilton_repair s
  have hex := two_edge_exchange s
  dsimp only at hex
  rw [reverse_edges,reverse_edges] at hex
  refine ⟨_,_,_,_,hnd,hc,hcard,ht,hrot,(reach_perm hrot).trans (same_support s).symm,?_,hnd',hc',hall⟩
  apply change_budget _ _ hex
  all_goals
    change (({_} : Multiset _) + {_}).card ≤ 2
    simp

theorem same_host_has_two_repair (t : ℕ) : HasTwoRepair (modulus t) := by
  have e : modulus t = 6*(2*t+1)+20 := by unfold modulus; omega
  rw [e]
  exact prior_repair _

private theorem move_under_iso {V : Type} (e : V → V → Bool) (f : V → V)
    (he : ∀ x y, e x y = e (f x) (f y)) {p q : List V} (h : q ∈ rightMoves e p) :
    q.map f ∈ rightMoves e (p.map f) := by
  unfold rightMoves at h ⊢
  rw [List.getLast?_map]
  cases hz : p.getLast? with
  | none => simp [hz] at h
  | some z =>
    simp only [hz,Option.map_some] at h ⊢
    change q.map f ∈ turnsFrom e (f z) (p.map f)
    rw [map_turns e e f p z (fun y _ => he z y)]
    exact List.mem_map_of_mem h

private theorem reach_under_iso {V : Type} (e : V → V → Bool) (f : V → V)
    (he : ∀ x y, e x y = e (f x) (f y)) {p q : List V} (h : Reach e p q) :
    Reach e (p.map f) (q.map f) := by
  induction h with
  | start => exact Reach.start
  | right _ h ih => exact Reach.right ih (move_under_iso e f he h)
  | left _ h ih =>
    have hh := move_under_iso e f he h
    rw [List.map_reverse] at hh ⊢
    exact Reach.left ih hh

private theorem map_edges {V : Type} (f : V → V) : ∀ p : List V,
    edges (p.map f) = (edges p).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | x::y::p => by
    have ih := map_edges f (y::p)
    simp only [List.map_cons] at ih
    simp [edges,ih]

private theorem map_budget {V : Type} (f : V → V) {k : ℕ} {p q : List V}
    (h : AtMost k p q) : AtMost k (p.map f) (q.map f) := by
  obtain ⟨i,a,b,ha,hb,ca,cb⟩ := h
  refine ⟨i.map (Sym2.map f),a.map (Sym2.map f),b.map (Sym2.map f),?_,?_,by simpa,by simpa⟩
  · simp [map_edges,ha]
  · simp [map_edges,hb]

/-- The low-cost and high-cost instances can be placed on exactly the same
support, with the same prescribed missing vertex. -/
theorem two_repair_at_hole (t : ℕ) (v : V (modulus t)) :
    ∃ p q r : List (V (modulus t)),
      p.Nodup ∧ p.Chain' (fun x y => adj x y = true) ∧
      (∀ x, x ∈ p ↔ x ≠ v) ∧ Trapped adj p ∧ Reach adj p q ∧ q.Perm r ∧ AtMost 2 q r ∧
      (v :: r).Nodup ∧ (v :: r).Chain' (fun x y => adj x y = true) ∧ ∀ x, x ∈ v :: r := by
  obtain ⟨p,q,r,u,hn,hc,_,ht,hreach,hrp,he,hs,hsc,hall⟩ := same_host_has_two_repair t
  obtain ⟨φ,hv⟩ := vertex_transitive (modulus t) u v
  have same (x y : V (modulus t)) : adj x y = adj (φ x) (φ y) :=
    Bool.eq_iff_iff.mpr ⟨φ.map_rel_iff.mpr,φ.map_rel_iff.mp⟩
  have hom (x y : V (modulus t)) (h : adj x y = true) : adj (φ x) (φ y) = true :=
    (same x y).symm.trans h
  have pu := (reach_perm hreach).symm.trans hrp
  have supp (x : V (modulus t)) : x ∈ p ↔ x ≠ u := by
    rw [pu.mem_iff]
    constructor
    · rintro h rfl
      exact (List.nodup_cons.mp hs).1 h
    · intro h
      exact (List.mem_cons.mp (hall x)).resolve_left h
  have expose : (u::r).map φ = v :: r.map φ := by simp [hv]
  refine ⟨p.map φ,q.map φ,r.map φ,hn.map φ.injective,
    List.chain'_map_of_chain' _ (fun _ _ h => hom _ _ h) hc,?_,?_,
    reach_under_iso adj φ same hreach, hrp.map _, map_budget φ he,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := φ.surjective x
    rw [← hv]
    simp [φ.injective.eq_iff,supp]
  · apply map_trapped _ _ _ _ ht (fun _ _ _ _ h => φ.injective h) hom
    intro x y h
    obtain ⟨z,rfl⟩ := φ.surjective y
    exact ⟨z,φ.map_rel_iff.mp h,rfl⟩
  · rw [← expose]; exact hs.map φ.injective
  · rw [← expose]; exact List.chain'_map_of_chain' _ (fun _ _ h => hom _ _ h) hsc
  · rw [← expose]
    intro x
    obtain ⟨y,rfl⟩ := φ.surjective x
    exact List.mem_map_of_mem (hall y)

end PosaExchange
