import EightAttainedGeometry
import PrimeRankFour
import SparseShieldCycle

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- At strict-tail rank at most six outside the two far-triangle primes,
a failed adverse order has at most seven attained blocks. -/
theorem rank_six_attained_size (r : ZMod p) (ord : orderOf r=5) (no11 : p≠11) (no31 : p≠31)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let O := tailOccupancy g R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P → S.ncard≤7 := by
  classical
  intro g P T O S nd law span rank bad
  let sp := SparseTerminal g (H.f i) T (D.f 4)
  let B := S \ {v | sp v}
  let C := S ∩ {v | sp v}
  let β := Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O
  change β≤6 at rank
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  obtain ⟨_,_,cap,pack,outside⟩ := prime_adverse_rank_obstruction r ord H D center far outer K R head last nz
    nd law span safe bad
  change S.ncard+B.ncard ≤ 2*β at cap
  change S.ncard ≤ B.ncard + B.ncard.choose 2 at pack
  by_contra! large
  have four : 4≤B.ncard := by
    by_contra! low
    have ub := (Nat.choose_le_choose 2 (show B.ncard≤3 by omega)).trans (show Nat.choose 3 2≤3 by decide)
    omega
  have eight : S.ncard=8 := by omega
  have fourB : B.ncard=4 := by omega
  have shield : g.block (H.f i)∈S := by
    by_contra miss
    have h := outside miss
    change S.ncard+B.ncard+2≤2*β at h
    omega
  have partition := Set.ncard_union_eq (s:=C) (t:=B) (by
    apply Set.disjoint_left.mpr
    intro x cx bx; exact bx.2 cx.2)
  have join : C ∪ B = S := by ext x; simp [C,B]
  rw [join,eight,fourB] at partition
  have fourC : C.ncard=4 := by omega
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : mate r (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  obtain ⟨stuck,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad
  obtain ⟨b,inj,base,mem,ring,pair,left,right⟩ := FourDestinations.eight_attained_octagon r ord no11 no31
    nt lt long absent stuck (show T.head?=some (D.f 4) from rfl) fourC fourB shield
  exact bad (PentagonFactor.CycleFlow.sparse_shield_cycle_repairs (n:=5) (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe b inj base ring
    (fun k _=>pair k) (mem 0) (mem 1) left right)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_attained_size
