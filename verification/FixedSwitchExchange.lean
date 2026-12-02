import FixedSwitch110
import OneSidedExchange
import ExchangeAfter

namespace CubicTrap.HaarPentagon.FixedSwitch110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 ElevenAtlas
private abbrev V := Vertex 11
private abbrev E := adj (3 : ZMod 11)
private abbrev h := atlasHole 3 0
set_option maxRecDepth 80000
set_option maxHeartbeats 10000000

private def w41 : Array Int := #[
  -2, 2, 0, 0, 2, 0, 0, 2, -2, 2, 0, 0, 0, 0, 0, 2, 0, 0,
  2, -2, 2, 0, 0, 0, 0, 2, -2, 2, 0, 0, 2, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 5, 4, -2, 2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0,
  2, 2, -2, 2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  -2, 2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 2, 0, 0, 2, 2, 0,
  -2, 2, 0, 0, 2, 0, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0]
private def w44 : Array Int := #[
  -2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, -2, 2, 0, 0, 2, 0, 0,
  2, -2, 2, 0, 0, 0, 0, 2, -2, 2, 0, 0, 2, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 5, 0, 2, -2, 4, 0, 0, 0, 0, 2, -2, 2, 0, 0,
  2, 2, 0, 0, 0, 0, 2, 0, 0, 2, -2, 2, -2, 2, 2, -2, 0, 2,
  -2, 2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 2, 0, 0, 0, 0, 0,
  -2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2,
  0, 0]
private def w100 : Array Int := #[
  -2, 2, 0, 0, 2, 0, 0, 2, -2, 2, 0, 0, 0, 0, 0, 2, 0, 0,
  2, -2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, -2, 2, 0, 2,
  -2, 2, 0, 0, 5, 2, -2, 2, 0, 2, 0, 0, 2, -2, -2, 2, 0, 0,
  2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1,
  -1, 1, 0, 0, 0, 2, 0, 0, -2, 2, 0, 0, 2, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, -1, 1, 1, -1, 0, 2, 0,
  0, 0]

private def weights (i : Fin 3) (x : V) : Int :=
  (if i=0 then w41 else if i=1 then w44 else w100).getD (lab x) 5

private def port (i : Fin 3) : V := vtx (if i=0 then 41 else if i=1 then 44 else 100)

private theorem ports : ∀z : V,E z h=true→∃i : Fin 3,z=port i := by decide +kernel
private theorem upperChain (w : V→Int) : ∀P : List V,P.Chain' (fun x y=>w x+w y≤2) →
    ∀a∈edges P,edgeWeight w a≤2
  | [],_,a,ha => by simp [edges] at ha
  | [_],_,a,ha => by simp [edges] at ha
  | x::y::T,law,a,ha => by
    change a∈{s(x,y)}+edges (y::T) at ha
    obtain ⟨ed,next⟩:=List.chain'_cons.mp law
    rcases Multiset.mem_add.mp ha with f|f
    · rw [Multiset.mem_singleton.mp f,edgeWeight_pair]; exact ed
    · exact upperChain w _ next _ f

private theorem upper (i : Fin 3) : ∀a∈edges path,edgeWeight (weights i) a≤2 :=
  upperChain _ path ((show ∀j : Fin 3,path.Chain' (fun x y=>weights j x+weights j y≤2) by decide +kernel) i)
private theorem nonnegative : ∀i : Fin 3,∀x y : V,E x y=true→0≤weights i x+weights i y := by decide +kernel
private theorem initial : ∀i : Fin 3,ends (weights i) path= -4 := by decide +kernel
private theorem target : ∀i : Fin 3,∀x : V,1≤weights i (port i)+weights i x := by decide +kernel

/-- Every legal reordering that can extend immediately at the hole differs
from the initial path by at least three undirected edge replacements. -/
theorem exposed_order_distance {Q : List V} {k : Nat} {z : V} (pm : path.Perm Q)
    (law : EdgeChain E Q) (cost : AtMost k path Q) (tip : IsEnd Q z) (near : E z h=true) : 3≤k := by
  obtain ⟨i,rfl⟩ := ports z near
  have hi := one_sided_endpoint_bound (M:=2) (weights i) pm cost (upper i)
    (edge_sums_nonnegative _ (nonnegative i) _ law)
  rw [initial] at hi
  have ne : Q≠[] := by
    intro eqv
    exact (show path≠[] by decide +kernel) (List.perm_nil.mp (eqv ▸ pm))
  obtain ⟨a,ha⟩ : ∃a,Q.head?=some a := Option.isSome_iff_exists.mp (by cases Q <;> simp_all)
  obtain ⟨b,hb⟩ : ∃b,Q.getLast?=some b := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  simp only [ends,ha,hb,Option.map_some,Option.getD_some] at hi
  change weights i a+weights i b ≤ -4+(k:Int)*2 at hi
  rcases tip with hd|tl
  · have eqv := Option.some.inj (ha.symm.trans hd)
    have lo := target i b
    rw [eqv] at hi
    omega
  · have eqv := Option.some.inj (hb.symm.trans tl)
    have lo := target i a
    rw [eqv] at hi
    omega

theorem full_protocol_cost {p q z : List V} {u : V} {a b k : Nat} (pre : Rotations E a path p)
    (pm : p.Perm q) (swap : AtMost k p q) (post : Rotations E b q z) (law : EdgeChain E z)
    (tip : IsEnd z u) (near : E u h=true) : 3≤a+k+b :=
  exposed_order_distance ((reach_perm pre.reach).symm.trans (pm.trans (reach_perm post.reach).symm)) law
    (budget_trans (budget_trans pre.budget swap) post.budget) tip near

end CubicTrap.HaarPentagon.FixedSwitch110
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.full_protocol_cost
