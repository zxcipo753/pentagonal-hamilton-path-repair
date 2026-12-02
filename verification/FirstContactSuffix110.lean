import TransferDonorComponents

namespace CubicTrap.HaarPentagon.Transfer110.Suffix
open Posa PosaExchange Alternating SharpRepair PentagonFactor RootMoves
open WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev vertex := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev V := Vertex 11
private abbrev r : ZMod 11 := 4
private abbrev K := withoutEdge (adj r) f (mate r f)

def row (i : Fin 3) : Fin 10 := ![2,6,9] i
def pivot (i : Fin 3) : V := vertex (![107,24,11] i)
def newTip (i : Fin 3) : V := vertex (![106,94,12] i)
def returnTo (i : Fin 3) : V := vertex (![31,90,92] i)
def size (i : Fin 3) : Nat := ![14,50,47] i

def suffix (i : Fin 3) : List V :=
  let U := catalogueRow (row i)
  U.drop (U.idxOf (vertex 19))
def earlier (i : Fin 3) : List V :=
  let U := catalogueRow (row i)
  U.take (U.idxOf (vertex 19))
def alternative (i : Fin 3) : List V :=
  let S := suffix i
  let n := S.idxOf (pivot i)+1
  S.take n ++ (S.drop n).reverse
def returns (i : Fin 3) (Y : List V) : List V :=
  match Y.getLast? with
  | none => []
  | some z => (earlier i).filter (K z)

set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

private theorem moves (i : Fin 3) :
    (rightMoves K (suffix i)).toFinset={suffix i,alternative i} ∧
    (rightMoves K (alternative i)).toFinset={suffix i,alternative i} := by
  revert i
  decide +kernel

/-- Exactly two physical rooted orders are reached on each shorter suffix.
The second order is obtained by the specified pivot and is the sole order
with a chord back into the donor prefix. In each case that chord is unique. -/
theorem three_sharp_suffixes (i : Fin 3) :
    catalogueRow (row i)=earlier i++suffix i ∧ (earlier i).getLast?=some (vertex 15) ∧
    (suffix i).length=size i ∧ (suffix i).take 2=[vertex 19,vertex 18] ∧
    K (vertex 89) (vertex 19)=true ∧ (before.drop 61).getLast?=some (vertex 89) ∧
    suffix i≠alternative i ∧
    (∀Y, Rooted K (suffix i) Y ↔ Y=suffix i ∨ Y=alternative i) ∧
    (alternative i).getLast?=some (newTip i) ∧ returns i (suffix i)=[] ∧
    returns i (alternative i)=[returnTo i] ∧ returnTo i≠vertex 15 := by
  have data : ∀j : Fin 3,
      catalogueRow (row j)=earlier j++suffix j ∧ (earlier j).getLast?=some (vertex 15) ∧
      (suffix j).length=size j ∧ (suffix j).take 2=[vertex 19,vertex 18] ∧
      K (vertex 89) (vertex 19)=true ∧ (before.drop 61).getLast?=some (vertex 89) ∧
      suffix j≠alternative j ∧
      (alternative j).getLast?=some (newTip j) ∧ returns j (suffix j)=[] ∧
      returns j (alternative j)=[returnTo j] ∧ returnTo j≠vertex 15 := by decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h⟩ := data i
  refine ⟨a,b,c,d,e,f,g,?_,h⟩
  intro Y
  constructor
  · intro run
    induction run with
    | refl => exact .inl rfl
    | tail _ mv ih =>
      rcases ih with rfl|rfl
      · simpa [(moves i).1] using (List.mem_toFinset.mpr mv)
      · simpa [(moves i).2] using (List.mem_toFinset.mpr mv)
  · rintro (rfl|rfl)
    · exact .refl
    · exact .tail .refl (List.mem_toFinset.mp (by simp [(moves i).1]))

end CubicTrap.HaarPentagon.Transfer110.Suffix
#print axioms CubicTrap.HaarPentagon.Transfer110.Suffix.three_sharp_suffixes
