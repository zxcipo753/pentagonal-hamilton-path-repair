import ElevenAtlasData
import ElevenAtlasReplay
import HoleFullProtocol

namespace CubicTrap.HaarPentagon.PaletteChartOverlap
open OriginalContact110 ElevenAtlas Posa PosaExchange Alternating SharpRepair

/-- A symmetric edge key for pentagonal labels. Only the three types of edge
at a port are needed. Collisions would merely weaken the resulting lower bound. -/
def key (x y : Nat) : Nat :=
  3 * min x y + (if x/5 ≠ y/5 then 2 else if max x y - min x y = 4 then 1 else 0)

private theorem key_comm (x y : Nat) : key x y=key y x := by
  simp only [key,min_comm y x,max_comm y x,ne_comm]

def missingCount (mask : Nat) : List Nat → Nat
  | [] | [_] => 0
  | x::y::xs => (!mask.testBit (key x y)).toNat + missingCount mask (y::xs)

private def missing (mask : Nat) : Sym2 Nat → Bool :=
  Sym2.lift ⟨fun x y => !mask.testBit (key x y),fun x y => congrArg (fun n => !mask.testBit n) (key_comm x y)⟩

private theorem count_eq (mask : Nat) : ∀P : List Nat,
    missingCount mask P = (edges P).countP (fun x => missing mask x = true)
  | [] => by simp [missingCount,edges]
  | [_] => by simp [missingCount,edges]
  | x::y::xs => by
    have h (a : Sym2 Nat) : ({a} : Multiset (Sym2 Nat)).countP (fun t=>missing mask t=true) =
        (missing mask a).toNat := by
      change (a ::ₘ 0).countP _ = _
      rw [Multiset.countP_cons]
      cases hz : missing mask a <;> simp [hz]
    simp only [missingCount,edges,Multiset.countP_add,h]
    rw [count_eq mask (y::xs)]
    rfl

theorem count_le_add_budget (mask : Nat) {a b : List Nat} {d : Nat} (budget : AtMost d a b) :
    missingCount mask b ≤ missingCount mask a+d := by
  rcases budget with ⟨s,x,y,ha,hb,_,hy⟩
  simp only [count_eq,ha,hb,Multiset.countP_add]
  have h := Multiset.countP_le_card (fun t=>missing mask t=true) y
  omega

def mask0 : Nat := 34777732635834671811176883130539171151277375973465887582688611746175845617751690524801168356852297

def mask4 : Nat := 4940645426195015128448632242712666742966275413453595000831886425464305925704507288008916992426573

def mask33 : Nat := 38515577541358756948042842531201434400908603719642472576051794739433086757937544508486755440511331

def mask34 : Nat := 34844467999741473001099712876020187881994435293300545563869767827697790950858450673167015971556142

end CubicTrap.HaarPentagon.PaletteChartOverlap
