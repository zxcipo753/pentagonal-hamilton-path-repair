import Opening
/-! Thirteen rotations place the reversed connector at the front of the walk.
A single letter represents the whole connector, in either orientation. -/
namespace CubicTrap.Alternating
open Posa CubicTrap.TwoExchange
namespace EntryWord

def rightCodes : List ℕ := [
    115,114,113,104,106,99,91,90,89,80,72,71,62,64,67,75,82,85,
    84,83,74,66,65,63,70,73,81,88,86,78,77,68,60,61,69,76,
    79,87,94,92,101,102,103,111,118,116,108,107,98,100,93,95,96,97,
    105,112,110,119,117,109]

def finalCodes : List ℕ := [
    0,1,9,16,14,6,5,3,10,8,17,18,19,27,29,20,22,15,
    7,4,2,11,12,13,21,23,24,25,33,40,43,42,50,59,57,49,
    48,47,38,30,31,28,26,35,36,44,46,39,41,32,34,37,45,52,
    55,54,53,51,58,56,65,63,70,73,81,83,84,85,82,75,77,68,
    60,61,69,76,74,66,67,64,62,71,72,80,89,90,91,88,86,78,
    79,87,94,92,101,99,106,104,113,114,115,112,105,97,96,95,93,100,
    98,107,108,109,117,119,110,102,103,111,118,116]

private inductive Atom where
  | vertex (code : ℕ) | forward | backward
  deriving DecidableEq, Inhabited

private def flipAtom : Atom → Atom
  | .vertex c => .vertex c
  | .forward => .backward
  | .backward => .forward

private def rev (s : List Atom) := s.reverse.map flipAtom

private def atom {α : Type} (f : ℕ → α) (M : List α) : Atom → List α
  | .vertex c => [f c]
  | .forward => M
  | .backward => M.reverse

private def val {α : Type} (f : ℕ → α) (M : List α) (s : List Atom) := s.flatMap (atom f M)

private theorem val_rev {α : Type} (f : ℕ → α) (M : List α) (s : List Atom) :
    val f M (rev s) = (val f M s).reverse := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h : atom f M (flipAtom a) = (atom f M a).reverse := by
      cases a <;> simp [atom,flipAtom]
    simpa [val,rev,List.reverse_cons,List.reverse_append,h] using
      congrArg (fun z => z ++ (atom f M a).reverse) ih

private theorem val_vertices {α : Type} (f : ℕ → α) (M : List α) (s : List ℕ) :
    val f M (s.map Atom.vertex) = s.map f := by
  induction s with
  | nil => rfl
  | cons a s ih => simpa [val,atom] using congrArg (List.cons (f a)) ih

private structure Move where
  left : Bool
  pivot : ℕ
  endpoint : ℕ
  deriving Inhabited

private def moves : List Move :=
  [⟨true,65,56⟩, ⟨true,67,66⟩, ⟨true,77,75⟩, ⟨true,79,78⟩,
   ⟨false,106,109⟩, ⟨true,74,76⟩, ⟨true,81,83⟩, ⟨true,91,88⟩,
   ⟨true,101,99⟩, ⟨true,110,102⟩, ⟨true,115,112⟩, ⟨false,106,104⟩,
   ⟨false,108,109⟩]

private def orient (left : Bool) (s : List Atom) := if left then rev s else s

private def initial := leftCodes.map Atom.vertex ++ [.forward] ++ rightCodes.map Atom.vertex

private def cut (s : List Atom) (p : ℕ) := s.idxOf (.vertex p)
private def pre (s : List Atom) (p : ℕ) := s.take (cut s p)
private def tail (s : List Atom) (p : ℕ) := s.drop (cut s p + 1)
private def act (s : List Atom) (m : Move) :=
  let o := orient m.left s
  orient m.left (pre o m.pivot ++ .vertex m.pivot :: rev (tail o m.pivot))

private def stages := moves.scanl act initial
private def stage (n : ℕ) := stages[n]!
private def spec (j : Fin 13) := moves[j.val]!

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert : ∀ j : Fin 13,
    let m := spec j
    let o := orient m.left (stage j.val)
    o = pre o m.pivot ++ .vertex m.pivot :: tail o m.pivot ∧
    o.getLast? = some (.vertex m.endpoint) ∧
    orient m.left (stage (j.val+1)) =
        pre o m.pivot ++ .vertex m.pivot :: rev (tail o m.pivot) ∧
    adj (atCode 0 m.endpoint) (atCode 0 m.pivot) = true := by decide

set_option maxRecDepth 20000 in
private theorem final_eq : stage 13 = .backward :: finalCodes.map Atom.vertex := by decide

private theorem one {m : ℕ} (M : List (V m)) (j : Fin 13) :
    Rotations adj 1 (val (atCode m) M (stage j.val)) (val (atCode m) M (stage (j.val+1))) := by
  let a := spec j
  let o := orient a.left (stage j.val)
  let w := orient a.left (stage (j.val+1))
  let f := atCode m
  obtain ⟨cutEq,lastEq,outEq,he⟩ := cert j
  have ht : (val f M o).getLast? = some (f a.endpoint) := by
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp lastEq
    change (val f M (orient (spec j).left (stage j.val))).getLast? = _
    simp [hl,val,atom,f,a]
  have he' : adj (f a.endpoint) (f a.pivot) = true := by
    simpa [f,a] using reduce_adj m he
  have hm : val f M w ∈ rightMoves adj (val f M o) := by
    unfold rightMoves
    rw [ht]
    apply turnsFrom_iff.mpr
    refine ⟨val f M (pre o a.pivot), f a.pivot, val f M (tail o a.pivot), ?_, he', ?_⟩
    · exact (congrArg (val f M) cutEq).trans (by simp [val,atom,o,a])
    · apply (congrArg (val f M) outEq).trans
      simpa only [val,List.flatMap_append,List.flatMap_cons,atom,List.singleton_append,
        o,a] using
          congrArg (fun z => val f M (pre o a.pivot) ++ f a.pivot :: z) (val_rev f M (tail o a.pivot))
  cases h : a.left
  · apply Rotations.right .start
    simpa [w,o,orient,h,f] using hm
  · have h' : (val f M (stage (j.val+1))).reverse ∈ rightMoves adj (val f M (stage j.val)).reverse := by
      simpa [w,o,orient,h,val_rev] using hm
    simpa [f] using Rotations.left (Rotations.start (p := val f M (stage j.val))) h'

set_option maxRecDepth 10000 in
/-- All connector lengths share the same thirteen rotations. -/
theorem word_entry (m : ℕ) (M : List (V m)) :
    Rotations adj 13 (leftCodes.map (atCode m) ++ M ++ rightCodes.map (atCode m))
      (M.reverse ++ finalCodes.map (atCode m)) := by
  have go (n : ℕ) (hn : n ≤ 13) :
      Rotations adj n (val (atCode m) M (stage 0)) (val (atCode m) M (stage n)) := by
    induction n with
    | zero => exact .start
    | succ n ih => exact (ih (by omega)).trans (one M ⟨n,by omega⟩)
  have h0 : stage 0 = initial := rfl
  have h1 (l r : List Atom) : val (atCode m) M (l ++ r) = val (atCode m) M l ++ val (atCode m) M r := by
    simp [val]
  have hv : val (atCode m) M [.forward] = M := by simp [val,atom]
  have hf (w : List Atom) : val (atCode m) M (.backward :: w) =
      M.reverse ++ val (atCode m) M w := rfl
  simpa only [h0,initial,final_eq,h1,hv,hf,val_vertices] using go 13 (by decide)
end EntryWord
end CubicTrap.Alternating
