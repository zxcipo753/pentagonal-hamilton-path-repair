import TransferDonorComponents
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange Alternating SharpRepair PentagonFactor RootMoves
open WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev vtx := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev param : ZMod 11 := 4
private abbrev G := adj param
private abbrev K := withoutEdge G f (mate param f)
private abbrev Vtx := Vertex 11
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private def stitched (i : Fin 10) := (catalogueRow i).reverse++vtx 76::before.drop 61
private def mid (i : Fin 10) : Fin 10 := ![0,4,3,4,4,7,5,7,7,8] i
private def dst (i : Fin 10) : Fin 10 := ![0,4,4,4,4,7,7,7,7,7] i
private def a (i : Fin 10) := let U:=catalogueRow (dst i); U.take (U.idxOf (vtx 19))
private def b (i : Fin 10) := let U:=catalogueRow (dst i); U.drop (U.idxOf (vtx 19)+1)
private def crossed (i : Fin 10) :=
  ((a i).reverse++(vtx 76::((before.drop 61)++vtx 19::b i))).reverse
private def result (i : Fin 10) :=
  vtx 76::((before.drop 61)++vtx 19::((a i).reverse++b i))

private theorem two_left {a b c : List Vtx}
    (u : a=b ∨ b.reverse∈rightMoves K a.reverse) (v : b=c ∨ c.reverse∈rightMoves K b.reverse) :
    ∃n≤2, Rotations K n a c := by
  have append {P Q R : List Vtx} {n} (r : Rotations K n P Q) (m : R.reverse∈rightMoves K Q.reverse) :
      Rotations K (n+1) P R := by simpa using Rotations.left r m
  rcases u with rfl|u <;> rcases v with rfl|v
  · exact ⟨0,by decide,.start⟩
  · exact ⟨1,by decide,append .start v⟩
  · exact ⟨1,by decide,append .start u⟩
  · exact ⟨2,by decide,append (append .start u) v⟩

/-- A kernel-checked protocol directly on each full physical list. All
preliminary turns preserve the distinguished matching-edge guard and the
edge exchange has the two displayed deletions and insertions. -/
theorem bounded_support_protocol (i : Fin 10) :
    let P:=(catalogueRow i).reverse++vtx 76::before.drop 61
    ∃n≤3, ∃S Q, Rotations K n P S ∧
      GuardedTurns G (fun W => ¬Uses W f (mate param f)) P S ∧
      edges S-edges Q={s(vtx 75,vtx 76)}+{s(vtx 15,vtx 19)} ∧
      edges Q-edges S={s(vtx 75,vtx 15)}+{s(vtx 18,vtx 19)} ∧
      S.Perm Q ∧ AtMost 2 S Q ∧ ¬Uses Q f (mate param f) ∧
      (h::Q).Nodup ∧ EdgeChain G (h::Q) ∧ ∀z : Vtx,z∈h::Q := by
  have table : ∀j : Fin 10, (stitched j=stitched (mid j) ∨
      (stitched (mid j)).reverse∈rightMoves K (stitched j).reverse) ∧
      (stitched (mid j)=stitched (dst j) ∨
      (stitched (dst j)).reverse∈rightMoves K (stitched (mid j)).reverse) ∧
      crossed j∈rightMoves K (stitched (dst j)) := by decide +kernel
  have full : ∀j : Fin 10, s(f,mate param f)∉edges (stitched j) ∧
      edges (crossed j)-edges (result j)={s(vtx 75,vtx 76)}+{s(vtx 15,vtx 19)} ∧
      edges (result j)-edges (crossed j)={s(vtx 75,vtx 15)}+{s(vtx 18,vtx 19)} ∧
      (crossed j).Perm (result j) ∧ s(f,mate param f)∉edges (result j) ∧
      (h::result j).Nodup ∧ (h::result j).Chain' (fun x y => G x y=true) ∧
      ∀z : Vtx,z∈h::result j := by
    intro j
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> revert j <;> decide +kernel
  obtain ⟨n,le,rs⟩ := two_left (table i).1 (table i).2.1
  have run := Rotations.right rs (table i).2.2
  obtain ⟨safe,removed,added,pm,unused,fin⟩ := full i
  have cost : AtMost 2 (crossed i) (result i) := by
    refine ⟨edges (crossed i) ⊓ edges (result i),edges (crossed i)-edges (result i),
      edges (result i)-edges (crossed i),?_,?_,?_,?_⟩
    · simpa only [add_comm] using (Multiset.sub_add_inter (edges (crossed i)) (edges (result i))).symm
    · simpa only [add_comm,Multiset.inter_comm] using (Multiset.sub_add_inter (edges (result i)) (edges (crossed i))).symm
    · rw [removed];decide +kernel
    · rw [added];decide +kernel
  exact ⟨n+1,by omega,_,_,run,shielded_trace safe run.reach,removed,added,pm,cost,unused,fin⟩
end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.bounded_support_protocol
