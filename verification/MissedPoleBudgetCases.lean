import DonorPathCheck

namespace CubicTrap.HaarPentagon.LongTail110.FirstRow.BudgetCases
open Posa PosaExchange Alternating SharpRepair PentagonFactor NatPathCheck
set_option maxRecDepth 80000
set_option maxHeartbeats 90000000

private def neighbours : Array (List Nat) := #[
  [4, 60], [], [3, 82], [2, 4], [0, 3], [9, 65],
  [7, 81], [6, 87], [9, 108], [5, 8], [11, 14], [10, 86],
  [13, 92], [12, 14], [10, 13], [16, 19], [15, 91], [18, 97],
  [17, 19], [15, 18], [21, 24], [20, 96], [23, 102], [22, 24],
  [20, 23], [26, 29], [25, 101], [28, 107], [27, 29], [25, 28],
  [31, 34], [30, 32], [31, 57], [34, 78], [30, 33], [39, 95],
  [37, 56], [36, 38], [37, 39], [35, 38], [41, 44], [40, 61],
  [43, 67], [42, 44], [40, 43], [46, 49], [45, 66], [48, 72],
  [47, 49], [45, 48], [51, 54], [50, 71], [53, 77], [52, 54],
  [50, 53], [56, 59], [36, 55], [32, 58], [57, 59], [55, 58],
  [0, 64], [41, 62], [61, 63], [62, 64], [60, 63], [5, 69],
  [46, 67], [42, 66, 68], [67, 69], [65, 68], [71, 74], [51, 70],
  [47, 73], [72, 74], [70, 73], [76, 79], [75, 77], [52, 76],
  [33, 79], [75, 78], [81, 84], [6, 80], [2, 83], [82, 84],
  [80, 83], [86, 89], [11, 85], [7, 88], [87, 89], [85, 88],
  [91, 94], [16, 90], [12, 93], [92, 94], [90, 93], [35, 99],
  [21, 97], [17, 96, 98], [97, 99], [95, 98], [101, 104], [26, 100],
  [22, 103], [102, 104], [100, 103], [106, 109], [105, 107], [27, 106],
  [8, 109], [105, 108]
]
def base (v : Nat) : List Nat := neighbours[v]?.getD []
private def physicalTable : Array (List Nat) := #[
  [4, 60], [], [3, 82], [2, 4, 103], [0, 3, 74], [6, 9, 65],
  [5, 7, 81], [6, 8, 87], [7, 9, 108], [5, 8, 79], [11, 14, 70], [10, 12, 86],
  [11, 13, 92], [12, 14, 58], [10, 13, 84], [16, 19, 75], [15, 17, 91], [16, 18, 97],
  [17, 19, 63], [15, 18, 89], [21, 24, 80], [20, 22, 96], [21, 23, 102], [22, 24, 68],
  [20, 23, 94], [26, 29, 85], [25, 27, 101], [26, 28, 107], [27, 29, 73], [25, 28, 99],
  [31, 34, 90], [30, 32, 106], [31, 33, 57], [32, 34, 78], [30, 33, 104], [36, 39, 95],
  [35, 37, 56], [36, 38, 62], [37, 39, 83], [35, 38, 109], [41, 44, 100], [40, 42, 61],
  [41, 43, 67], [42, 44, 88], [40, 43, 59], [46, 49, 105], [45, 47, 66], [46, 48, 72],
  [47, 49, 93], [45, 48, 64], [51, 54, 55], [50, 52, 71], [51, 53, 77], [52, 54, 98],
  [50, 53, 69], [50, 56, 59], [36, 55, 57], [32, 56, 58], [13, 57, 59], [44, 55, 58],
  [0, 61, 64], [41, 60, 62], [37, 61, 63], [18, 62, 64], [49, 60, 63], [5, 66, 69],
  [46, 65, 67], [42, 66, 68], [23, 67, 69], [54, 65, 68], [10, 71, 74], [51, 70, 72],
  [47, 71, 73], [28, 72, 74], [4, 70, 73], [15, 76, 79], [75, 77], [52, 76, 78],
  [33, 77, 79], [9, 75, 78], [20, 81, 84], [6, 80, 82], [2, 81, 83], [38, 82, 84],
  [14, 80, 83], [25, 86, 89], [11, 85, 87], [7, 86, 88], [43, 87, 89], [19, 85, 88],
  [30, 91, 94], [16, 90, 92], [12, 91, 93], [48, 92, 94], [24, 90, 93], [35, 96, 99],
  [21, 95, 97], [17, 96, 98], [53, 97, 99], [29, 95, 98], [40, 101, 104], [26, 100, 102],
  [22, 101, 103], [3, 102, 104], [34, 100, 103], [45, 106, 109], [31, 105, 107], [27, 106, 108],
  [8, 107, 109], [39, 105, 108]
]
def allEdges (v : Nat) : List Nat := physicalTable[v]?.getD []
def isBanned (i : Bool) (a b : Nat) : Bool :=
  if i then (a==16 && b==17) || (a==17 && b==16)
  else (a==15 && b==75) || (a==75 && b==15)
def extra (i : Bool) (v : Nat) := (allEdges v).filter (fun w=>!(base v).contains w && !isBanned i v w)


def costFrom : Nat → List Nat → Nat
  | _,[]=>0
  | a,b::T=>(if b∈base a then 0 else 1) + costFrom b T


/-- The zero-budget branch uses the verified rooted path enumerator on
the theta. With positive budget a step outside the theta spends one unit. -/
def viable (i : Bool) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,_,_=>true
  | n+1,v,mask,b,hint=>
    if b=0 then !(enumerate base (n+1) v mask [] hint).isEmpty else
      let go (x b' : Nat) := mask.testBit x &&
        viable i n x (mask ^^^ 2^x) b' (((base v).filter (fun z=>mask.testBit z && z != x))++hint)
      (base v).any (fun x=>go x b) || (extra i v).any (fun x=>go x (b-1))

private theorem base_chain {v : Nat} {S : List Nat} (cost : costFrom v S=0) :
    EdgeChain (edge base) (v::S) := by
  induction S generalizing v with
  | nil => simp [EdgeChain]
  | cons x S ih =>
    have symm (a b : Nat) (ab : b∈base a) : a∈base b := by
      have bounded (a b : Nat) (mem : b∈base a) : a<110 ∧ b<110 := by
        have ha : a<110 := by
          by_contra h
          have o : neighbours[a]? = none := Array.getElem?_eq_none (by simpa [neighbours] using Nat.le_of_not_lt h)
          simp [base,o] at mem
        have tab : ∀i : Fin 110, ∀j∈base i.val, j<110 := by decide +kernel
        exact ⟨ha,tab ⟨a,ha⟩ _ mem⟩
      obtain ⟨ha,hb⟩ := bounded a b ab
      have tb : ∀ i j : Fin 110, j.val∈base i.val → i.val∈base j.val := by decide +kernel
      exact tb ⟨a,ha⟩ ⟨b,hb⟩ ab
    simp only [costFrom] at cost
    split at cost
    next yes => exact List.chain'_cons.mpr ⟨by simp [edge,yes,symm _ _ yes],ih (by omega)⟩
    next no => omega

theorem viable_of_path (i : Bool) {v mask b : Nat} {T hint : List Nat}
    (nd : (v::T).Nodup) (bits : ∀j,mask.testBit j=true ↔ j∈T)
    (law : (v::T).Chain' (fun a x=>x∈base a ∨ x∈extra i a)) (cost : costFrom v T≤b) :
    viable i T.length v mask b hint=true := by
  induction T generalizing v mask b hint with
  | nil => rfl
  | cons x T ih =>
    have pair := List.chain'_cons.mp law
    have next : ∀j,(mask ^^^ 2^x).testBit j=true ↔ j∈T := by
      intro j
      rw [Nat.testBit_xor,Nat.testBit_two_pow]
      by_cases hj : x=j
      · subst j; simp [(bits x).mpr (.head _),(List.nodup_cons.mp (List.nodup_cons.mp nd).2).1]
      · simp [hj,bits,Ne.symm hj]
    cases b with
    | zero =>
      have mem := enumerate_complete base v mask [] hint (x::T) nd (base_chain (by omega)) bits
      simpa [viable,List.isEmpty_eq_false_iff, List.ne_nil_of_mem mem] using List.ne_nil_of_mem mem
    | succ b =>
      simp only [List.length_cons,viable,Nat.succ_ne_zero,if_false,Bool.or_eq_true]
      let hint' := ((base v).filter (fun z=>mask.testBit z && z != x))++hint
      by_cases xb : x∈base v
      · exact .inl (List.any_eq_true.mpr ⟨x,xb,Bool.and_eq_true_iff.mpr ⟨(bits _).mpr (.head _),
          ih (hint:=hint') (List.nodup_cons.mp nd).2 next pair.2 (by simpa [costFrom,xb] using cost)⟩⟩)
      · apply Or.inr
        exact List.any_eq_true.mpr ⟨x,pair.1.resolve_left xb,Bool.and_eq_true_iff.mpr ⟨(bits _).mpr (.head _),
          ih (hint:=hint') (List.nodup_cons.mp nd).2 next pair.2 (by simp [costFrom,xb] at cost; omega)⟩⟩


def pool := (List.range 110).erase 1
def starts : List Nat := [0,2,76]
def cert (i : Bool) (z : Nat) :=
  viable i 108 z (bitMask (pool.erase z)) 2 []


private theorem no_false0 : cert false 0=false := by decide +kernel
private theorem no_false2 : cert false 2=false := by decide +kernel
private theorem no_false76 : cert false 76=false := by decide +kernel
private theorem no_true0 : cert true 0=false := by decide +kernel
private theorem no_true2 : cert true 2=false := by decide +kernel
private theorem no_true76 : cert true 76=false := by decide +kernel

theorem no_routes (i : Bool) (z : Nat) (hz : z∈starts) : cert i z=false := by
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · cases i
    · exact no_false0
    · exact no_true0
  · cases i
    · exact no_false2
    · exact no_true2
  · cases i
    · exact no_false76
    · exact no_true76

end CubicTrap.HaarPentagon.LongTail110.FirstRow.BudgetCases
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.BudgetCases.no_routes
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.BudgetCases.viable_of_path
