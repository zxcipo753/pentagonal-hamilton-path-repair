import Sharp
import Mathlib.Data.Sym.Sym2

/-! A two-edge exchange turns the deficient-one trap into a Hamilton path. -/
namespace CubicTrap
namespace SharpRepair
open Posa

private def atPivot (p : List (V 0)) (i : ℕ) : List (V 0) :=
  let j := p.idxOf (atCode 0 i) + 1
  p.take j ++ (p.drop j).reverse

private def trail := [6,16,27,30,40,42,52,47,30,28].scanl atPivot (sharpRoom false)
private def stage (i : Fin 11) := trail[i.val]!

def replacement := ([0,8,17,15,22,25,24,32,41,42,43,51,58,56,48,47,45,37,34,27,19,
    18,26,28,31,39,46,49,57,59,50,52,55,54,53,44,36,35,33,40,38,30,29,20,12,11,2,4,
    7,6,5,3,10,13,21,23,14,16,9] : List ℕ).map (atCode 0)

private theorem replacement_perm : replacement.Perm (sharpRoom false) := by decide
private theorem new_vertex : atCode 0 1 ∉ sharpRoom false := by decide
private theorem ten_moves : ∀ j : Fin 10, stage j.succ ∈ rightMoves adj (stage j.castSucc) := by
  set_option maxRecDepth 10000 in decide

private def tailStrip (t : ℕ) := bridge t ++ (sharpRoom true).map (farRoom t)
def assemble (t : ℕ) (p : List (V 0)) := ((p.reverse ++ tailStrip t).map (reduce (6*t+20)))
private theorem original (t) : assemble t (stage 0) = sharpWitness t := by
  simp [assemble,show stage 0 = sharpRoom false from rfl,sharpWitness,sharpSeed,tailStrip,List.append_assoc]

/-- Lift any rooted rotation under a graph homomorphism and prefix the fixed end. -/
private theorem lift_move {X Y : Type} {e : X → X → Bool} {e' : Y → Y → Bool}
    (f : X → Y) (hom : ∀ x y, e x y = true → e' (f x) (f y) = true)
    (front : List Y) {p q : List X} (h : q ∈ rightMoves e p) :
    front ++ q.map f ∈ rightMoves e' (front ++ p.map f) := by
  unfold rightMoves at h ⊢
  cases hh : p.getLast? with
  | none => simp [hh] at h
  | some z =>
    simp only [hh] at h
    rw [List.getLast?_append,List.getLast?_map,hh]
    obtain ⟨l,x,r,hl,he,hq⟩ := turnsFrom_iff.mp h
    apply turnsFrom_iff.mpr
    refine ⟨front ++ l.map f, f x, r.map f, ?_, hom _ _ he, ?_⟩
    · simp [hl,List.append_assoc]
    · simp [hq,List.append_assoc]

/-- Ten rotations on the deficient side leave the opposite room and corridor fixed. -/
theorem ten_rotations (t : ℕ) : Reach adj (sharpWitness t) (assemble t (stage 10)) := by
  have step (j : Fin 10) (h : Reach adj (sharpWitness t) (assemble t (stage j.castSucc))) :
      Reach adj (sharpWitness t) (assemble t (stage j.succ)) := by
    have lift := lift_move (reduce (6*t+20)) (fun _ _ h => reduce_adj _ h)
      ((tailStrip t).map (reduce (6*t+20))).reverse (ten_moves j)
    have l : ((assemble t (stage j.succ)).reverse) ∈ rightMoves adj ((assemble t (stage j.castSucc)).reverse) := by
      simpa [assemble] using lift
    simpa using Reach.left h l
  have h0 : Reach adj (sharpWitness t) (assemble t (stage 0)) := original t ▸ Reach.start
  exact step 9 (step 8 (step 7 (step 6 (step 5 (step 4 (step 3 (step 2 (step 1 (step 0 h0)))))))))

/-- Edge multiplicities are independent of which direction an edge is traversed. -/
def edges {α : Type} : List α → Multiset (Sym2 α)
  | x::y::xs => {s(x,y)} + edges (y::xs)
  | _ => 0

private theorem prefix_edges {α : Type} (front : List α) (x : α) (tail : List α) :
    edges (front ++ x::tail) = edges (front ++ [x]) + edges (x::tail) := by
  induction front with
  | nil => simp [edges]
  | cons a as ih =>
    cases as with
    | nil => simp [edges]
    | cons b bs =>
      simpa only [List.cons_append,edges,add_assoc] using congrArg ({s(a,b)} + ·) ih

private theorem edges_map {α β : Type} (f : α → β) (p : List α) :
    edges (p.map f) = (edges p).map (Sym2.map f) := by
  induction p with
  | nil => simp [edges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edges]
    | cons y ys =>
      simpa only [List.map_cons,edges,Multiset.map_add,Multiset.map_singleton,Sym2.map_pair_eq] using
        congrArg ({s(f x,f y)} + ·) ih

private def changes {α : Type} (f : ℕ → α) (a b c d : ℕ) : Multiset (Sym2 α) :=
  {s(f a,f b)} + {s(f c,f d)}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem local_swap : edges (stage 10) + changes (atCode 0) 11 12 13 21 =
    edges replacement + changes (atCode 0) 9 11 12 13 := by decide

/-- In every quotient the stage after ten rotations and the replacement differ
by precisely the labelled two-edge exchange, with multiplicities. -/
theorem two_edge_exchange (t : ℕ) :
    let f := reduce (6*t+20) ∘ atCode 0
    edges (assemble t (stage 10)).reverse + changes f 11 12 13 21 =
    edges (assemble t replacement).reverse + changes f 9 11 12 13 := by
  let F := reduce (6*t+20)
  have h := congrArg (Multiset.map (Sym2.map F)) local_swap
  simp only [Multiset.map_add,changes,Multiset.map_singleton,Sym2.map_pair_eq,← edges_map] at h
  have h₁ : (stage 10).head? = some (0,0) := by decide
  have h₂ : replacement.head? = some (0,0) := by decide
  obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp h₁
  obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp h₂
  simp only [assemble,List.map_append,List.reverse_append,List.map_reverse,List.reverse_reverse,hu,hv,List.map_cons]
  rw [prefix_edges _ _ (u.map F),prefix_edges _ _ (v.map F)]
  simp only [add_assoc]
  apply congrArg (fun k => edges (((tailStrip t).map F).reverse ++ [F (0,0)]) + k)
  simpa [F,hu,hv,changes] using h

def missing (t : ℕ) := reduce (6*t+20) (atCode 0 1)

private theorem missing_outside (t : ℕ) : missing t ∉ sharpWitness t := by
  intro hx
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
  have := sharpSeed_bounds t y hy
  have hz : height (atCode 0 1) = 0 := rfl
  have eq : y = atCode 0 1 := by
    apply band_inj (-6*(t:ℤ)-10) _ _ he <;> push_cast <;> omega
  subst y
  rcases List.mem_append.mp hy with hl|hr
  · rcases List.mem_append.mp hl with hl|hb
    · exact new_vertex (List.mem_reverse.mp hl)
    · have := bridge_bounds hb; omega
  · have := sharp_right_band (sharp_mem true) hr; omega

theorem same_support (t : ℕ) : (assemble t replacement).Perm (sharpWitness t) := by
  rw [← original t]
  apply List.Perm.map
  apply List.Perm.append_right
  exact (List.reverse_perm _).trans (replacement_perm.trans (List.reverse_perm _).symm)

def completed (t : ℕ) := missing t :: assemble t replacement

/-- The exchanged ordering uses precisely the old support, and appending
its one missing vertex produces a Hamilton path in every graph in the family. -/
theorem hamilton_repair (t : ℕ) :
    (completed t).Nodup ∧ (completed t).Chain' (fun x y => adj x y = true) ∧
    ∀ x : V (6*t+20), x ∈ completed t := by
  have hn : (completed t).Nodup :=
    List.nodup_cons.mpr ⟨fun h => missing_outside t ((same_support t).mem_iff.mp h),
      (same_support t).nodup_iff.mpr (sharpCounterexample t).1⟩
  refine ⟨hn,?_,?_⟩
  · have hpath : (replacement ++ [atCode 0 1]).Chain' (fun x y => adj x y = true) := by decide
    have hhead : (replacement ++ [atCode 0 1]).head? = some (0,0) := by decide
    have hh : (((replacement ++ [atCode 0 1]).reverse ++ bridge t ++ (sharpRoom true).map (farRoom t)).map
        (reduce (6*t+20))).Chain' (fun x y => adj x y = true) := List.chain'_map_of_chain' (reduce (6*t+20)) (fun _ _ h => reduce_adj _ h)
      (sharpStitch_chain t _ hpath hhead)
    simpa [completed,missing,assemble,tailStrip,List.append_assoc] using hh
  · intro x
    letI : NeZero (6*t+20) := ⟨by omega⟩
    have hc : (completed t).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hn]
      have hsize := (sharpCounterexample t).2.2.2.1
      have hp := (same_support t).length_eq
      simp only [completed,List.length_cons,Fintype.card_prod,ZMod.card,Fintype.card_fin]; omega
    exact List.mem_toFinset.mp (hc ▸ Finset.mem_univ x)
end SharpRepair
end CubicTrap
