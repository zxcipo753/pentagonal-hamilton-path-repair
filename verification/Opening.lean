import StripWitness
import DoubleShortcut
import RotationCount

/-! The one simultaneous exchange is confined to the first sixty-vertex end.
The same seven rotations and the same two cut positions work at every order. -/
namespace CubicTrap.Alternating
open TwoExchange Posa PosaExchange SharpRepair

/-- Cut after the specified number of vertices and reverse the remaining suffix. -/
private def pivotCut (p : List (V 0)) (n : ℕ) := p.take n ++ (p.drop n).reverse

private def preparatory := [5,25,39,53,31,47,37].scanl pivotCut (sharpRoom true)
private def stage (j : Fin 8) := preparatory[j.val]!

private theorem fixed_moves : ∀ j : Fin 7,
    stage j.succ ∈ rightMoves adj (stage j.castSucc) := by
  set_option maxRecDepth 10000 in decide

/-- Explicitly ordered from the unchanged root to the new free endpoint, code 56. -/
def openRoom : List (V 0) := ([0,1,9,16,14,6,5,3,10,8,17,18,19,27,29,20,22,15,7,4,
  2,11,12,13,21,23,24,25,33,40,43,42,50,59,57,49,48,47,38,30,31,28,26,35,
  36,44,46,39,41,32,34,37,45,52,55,54,53,51,58,56] : List ℕ).map (atCode 0)

theorem openRoom_chain : openRoom.Chain' (fun x y => adj x y = true) := by decide
theorem openRoom_head : openRoom.head? = some (0,0) := by decide
theorem openRoom_last : openRoom.getLast? = some (atCode 0 56) := by decide

private def removed : Multiset (Sym2 (V 0)) :=
  {s(atCode 0 48, atCode 0 56)} + {s(atCode 0 46, atCode 0 49)}
private def inserted : Multiset (Sym2 (V 0)) :=
  {s(atCode 0 48, atCode 0 49)} + {s(atCode 0 39, atCode 0 46)}
private def retained := edges (stage 7) - removed

private theorem local_exchange : AtMost 2 (stage 7) openRoom := by
  refine ⟨retained,removed,inserted,?_,?_,?_,?_⟩ <;>
    set_option maxRecDepth 10000 in decide
private theorem local_perm : (stage 7).Perm openRoom := by decide

private def rest (t : ℕ) := middle t ++ (sharpRoom true).map (twist t)
private def assemble (t : ℕ) (p : List (V 0)) :=
  (p.reverse ++ rest t).map (reduce (modulus t))

/-- The full ordering immediately after the simultaneous repair. -/
def afterOpen (t : ℕ) := assemble t openRoom

theorem afterOpen_eq (t : ℕ) : afterOpen t =
    ((openRoom.reverse ++ middle t ++ (sharpRoom true).map (twist t)).map (reduce (modulus t))) := by
  simp [afterOpen,assemble,rest,List.append_assoc]

private theorem init (t : ℕ) : assemble t (stage 0) = TwoExchange.witness t := by
  simp [assemble,rest,show stage 0 = sharpRoom true from rfl,TwoExchange.witness,seed,List.append_assoc]

/-- A fixed-root rotation extends along any fixed prefix, including after
mapping a strip to a cylindrical quotient. -/
theorem prefix_map_move {X Y : Type} {e : X → X → Bool} {e' : Y → Y → Bool}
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

private theorem opening_rotations (t : ℕ) :
    Rotations adj 7 (TwoExchange.witness t) (assemble t (stage 7)) := by
  have step (j : Fin 7) (h : Rotations adj j.val (TwoExchange.witness t) (assemble t (stage j.castSucc))) :
      Rotations adj (j.val+1) (TwoExchange.witness t) (assemble t (stage j.succ)) := by
    have hr := prefix_map_move (reduce (modulus t)) (fun _ _ h => reduce_adj _ h)
      ((rest t).map (reduce (modulus t))).reverse (fixed_moves j)
    have hl : (assemble t (stage j.succ)).reverse ∈ rightMoves adj ((assemble t (stage j.castSucc)).reverse) := by
      simpa [assemble] using hr
    simpa using Rotations.left h hl
  have hstart : Rotations adj 0 (TwoExchange.witness t) (assemble t (stage 0)) := init t ▸ Rotations.start
  exact step 6 (step 5 (step 4 (step 3 (step 2 (step 1 (step 0 hstart))))))

private theorem prepend_edges {α : Type} (front : List α) (x : α) (tail : List α) :
    edges (front ++ x::tail) = edges (front ++ [x]) + edges (x::tail) := by
  induction front with
  | nil => simp [edges]
  | cons a as ih =>
    cases as with
    | nil => simp [edges]
    | cons b bs =>
      simpa only [List.cons_append,edges,add_assoc] using congrArg ({s(a,b)} + ·) ih

private theorem mapped_edges {α β : Type} (f : α → β) : ∀ p : List α,
    edges (p.map f) = (edges p).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | x::y::zs => by
    simp only [List.map_cons,edges,Multiset.map_add,Multiset.map_singleton,Sym2.map_pair_eq]
    rw [← List.map_cons, mapped_edges f (y::zs)]

private theorem lifted_exchange {α β : Type} (f : α → β) (front : List β) {k : ℕ}
    {p q : List α} {root : α} (hp : p.head? = some root) (hq : q.head? = some root) (h : AtMost k p q) :
    AtMost k (front ++ p.map f) (front ++ q.map f) := by
  obtain ⟨c,d,a,hp',hq',hd,ha⟩ := h
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hp
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hq
  refine ⟨edges (front ++ [f root]) + c.map (Sym2.map f),d.map (Sym2.map f),
    a.map (Sym2.map f),?_,?_,by simpa using hd,by simpa using ha⟩
  · rw [List.map_cons,prepend_edges,← List.map_cons,mapped_edges,hp',Multiset.map_add,add_assoc]
  · rw [List.map_cons,prepend_edges,← List.map_cons,mapped_edges,hq',Multiset.map_add,add_assoc]

private theorem assembled_exchange (t : ℕ) : AtMost 2 (assemble t (stage 7)) (afterOpen t) := by
  obtain ⟨c,d,a,hp,hq,hd,ha⟩ := lifted_exchange (reduce (modulus t))
    ((rest t).map (reduce (modulus t))).reverse (show (stage 7).head?= some (0,0) by decide)
    openRoom_head local_exchange
  refine ⟨c,d,a,?_,?_,hd,ha⟩
  · rw [← reverse_edges (assemble t (stage 7))]; simpa [assemble] using hp
  · rw [← reverse_edges (afterOpen t)]; simpa [afterOpen,assemble] using hq

theorem afterOpen_chain (t : ℕ) : (afterOpen t).Chain' (fun x y => adj x y = true) := by
  have h := (strip_witness t).2.1
  rw [← init] at h
  simp only [assemble,List.map_append] at h
  obtain ⟨_,tail,join⟩ := List.chain'_append.mp h
  have hnew : (openRoom.reverse.map (reduce (modulus t))).Chain' (fun x y => adj x y = true) :=
    List.chain'_map_of_chain' (reduce (modulus t)) (fun _ _ e => reduce_adj _ e)
    (List.chain'_reverse.mpr (openRoom_chain.imp (fun _ _ e => adj_symm e)))
  simp only [afterOpen,assemble,List.map_append]
  apply List.chain'_append.mpr
  refine ⟨hnew,tail,?_⟩
  intro x hx y hy
  apply join x _ y hy
  simpa [List.getLast?_map, openRoom_head,show (stage 0).head?=some (0,0) by decide] using hx

theorem opening_counted (t : ℕ) : ∃ r,
    Rotations adj 7 (TwoExchange.witness t) r ∧ r.Perm (afterOpen t) ∧ AtMost 2 r (afterOpen t) ∧
    (afterOpen t).Chain' (fun x y => adj x y = true) := by
  refine ⟨assemble t (stage 7), opening_rotations t,?_,assembled_exchange t,afterOpen_chain t⟩
  apply List.Perm.map
  exact (((stage 7).reverse_perm.trans local_perm).trans openRoom.reverse_perm.symm).append_right _

theorem opening (t : ℕ) : ∃ r,
    Reach adj (TwoExchange.witness t) r ∧ r.Perm (afterOpen t) ∧ AtMost 2 r (afterOpen t) ∧
    (afterOpen t).Chain' (fun x y => adj x y = true) := by
  obtain ⟨r,hr,rest'⟩ := opening_counted t
  exact ⟨r,hr.reach,rest'⟩

/-- The repaired sixty-vertex end in free-to-root order. -/
def leftCodes : List ℕ := [56,58,51,53,54,55,52,45,37,34,32,41,39,46,44,36,35,26,28,31,30,38,
  47,48,49,57,59,50,42,43,40,33,25,24,23,21,13,12,11,2,4,7,15,22,20,29,27,19,18,17,8,10,3,5,6,14,16,9,1,0]
theorem openRoom_eq_codes : openRoom.reverse = leftCodes.map (atCode 0) := by decide

@[simp] theorem reduce_code (m c : ℕ) : reduce m (atCode 0 c) = atCode m c := by
  apply Prod.ext
  · change ((↑((c/6 : ℕ) : ℤ)) : ZMod m) = ↑(c/6 : ℕ)
    exact Int.cast_natCast (c/6)
  · rfl

theorem afterOpen_parts (t : ℕ) : afterOpen t =
    leftCodes.map (atCode (modulus t)) ++ (middle t).map (reduce (modulus t)) ++
      ((sharpRoom true).map (twist t)).map (reduce (modulus t)) := by
  simp [afterOpen_eq,openRoom_eq_codes,List.map_map,Function.comp_def]

end CubicTrap.Alternating
