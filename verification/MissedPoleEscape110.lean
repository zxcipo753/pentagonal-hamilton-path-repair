import LongTailPoleObstruction
import MissedPoleBudgetCases

namespace CubicTrap.HaarPentagon.LongTail110.FirstRow
open Posa PosaExchange Alternating SharpRepair PentagonFactor OriginalContact110 NatPathCheck
open WrongWay110 (h f)
open BudgetCases
private abbrev V := Vertex 11
private abbrev original := start 0
set_option maxRecDepth 80000
set_option maxHeartbeats 90000000

/-- The two cuts separate three intervals of the starting order.
Reattaching the third interval to the first and reversing the middle one
puts 76 at the far end. -/
def directOrder : List V :=
  original.take 49 ++ original.drop 105 ++ ((original.drop 49).take 56).reverse

theorem direct_two_edge_repair :
    edges original-edges directOrder = {s(vtx 15,vtx 16)}+{s(vtx 75,vtx 76)} ∧
    edges directOrder-edges original = {s(vtx 15,vtx 75)}+{s(vtx 16,vtx 17)} ∧
    original.Perm directOrder ∧ AtMost 2 original directOrder ∧
    ¬Uses directOrder f (mate param f) ∧ directOrder.head?=some (vtx 68) ∧
    directOrder.getLast?=some (vtx 76) ∧ (directOrder++[h]).Nodup ∧
    EdgeChain G (directOrder++[h]) ∧ ∀v : V,v∈directOrder++[h] := by
  have removed : edges original-edges directOrder={s(vtx 15,vtx 16)}+{s(vtx 75,vtx 76)} := by decide +kernel
  have added : edges directOrder-edges original={s(vtx 15,vtx 75)}+{s(vtx 16,vtx 17)} := by decide +kernel
  have cost : AtMost 2 original directOrder := by
    refine ⟨edges original ⊓ edges directOrder,edges original-edges directOrder,
      edges directOrder-edges original,by decide +kernel,by decide +kernel,?_,?_⟩
    · rw [removed]; decide
    · rw [added]; decide
  exact ⟨removed,added,by decide +kernel,cost,by unfold Uses; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- Number of consecutive edges outside the original spanning theta. -/
def offThetaCost (Q : List V) : Nat :=
  match Q.map lab with
  | []=>0
  | a::S=>costFrom a S

open private CubicTrap.Alternating.peel_uses from LadderDegree

private def incident (v : V) : List V → List V
  | x::y::T => ((if v=x then [y] else []) ++ (if v=y then [x] else [])) ++ incident v (y::T)
  | _ => []

private theorem incident_iff {v w : V} (Q : List V) : w∈incident v Q ↔ Uses Q v w := by
  induction Q with
  | nil => simp [incident,Uses,edges]
  | cons x S ih =>
    cases S with
    | nil => simp [incident,Uses,edges]
    | cons y S =>
      rw [incident,List.mem_append,ih,CubicTrap.Alternating.peel_uses]
      simp only [List.mem_append, List.mem_ite_nil_right,List.mem_singleton]

private def row (v : V) :=
  ([vtx 67,vtx 68] :: [ [vtx 17,vtx 97], original ]).flatMap (incident v)

theorem theta_table (a b : V) :
    lab b ∈ base (lab a) ↔ Uses original a b ∨ s(a,b)=s(vtx 67,vtx 68) ∨ s(a,b)=s(vtx 17,vtx 97) := by
  have tab : ∀ v : V, (base (lab v)).Perm ((row v).map lab) := by decide +kernel
  have inj : Function.Injective lab :=
    Function.LeftInverse.injective (g:=vtx) (by decide +kernel : ∀u : V,vtx (lab u)=u)
  rw [(tab a).mem_iff]
  simp only [List.mem_map,inj.eq_iff,exists_eq_right]
  simp only [row,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,incident_iff]
  simp only [Uses,edges,Multiset.add_zero,Multiset.mem_singleton]
  tauto

private def banLeft (i : Bool) := vtx (if i then 16 else 15)
private def banRight (i : Bool) := vtx (if i then 17 else 75)
private def verts : List V := (List.range 110).map vtx
private def allowedB (j : Bool) (a b : V) : Bool :=
  (a == h) || (b == h) || !(withoutEdge G (banLeft j) (banRight j) a b) ||
  ((base (lab a)).contains (lab b) || (extra j (lab a)).contains (lab b))
private theorem complete_verts (a : V) : a∈verts := by revert a; decide +kernel
private theorem physical_table_true (i : Bool) : verts.all (fun a=>verts.all (allowedB i a))=true := by
  cases i <;> decide +kernel
private theorem allowed_edge (i : Bool) (a b : V) (ah : a≠h) (bh : b≠h)
    (edge : withoutEdge G (banLeft i) (banRight i) a b=true) :
    lab b∈base (lab a) ∨ lab b∈extra i (lab a) := by
  have ha := List.all_eq_true.mp (physical_table_true i) a (complete_verts a)
  have hb := List.all_eq_true.mp ha b (complete_verts b)
  simpa [allowedB,ah,bh,edge] using hb

private theorem root_label (z : V) (sees : G z h=true) : lab z∈starts := by
  revert z
  decide +kernel

open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget
private theorem row_masked (i : Bool) {Q : List V} (perm : Q.Perm original) (leg : EdgeChain G Q)
    (avoid : ¬Uses Q (banLeft i) (banRight i)) :
    (Q.map lab).Chain' (fun a x=>x∈base a ∨ x∈extra i a) := by
  have guard := CubicTrap.PentagonFactor.guarded_chain (banLeft i) (banRight i) leg avoid
  have outside : ∀x∈Q, x≠h := fun x hx eqv=> (by decide +kernel : h∉original) (eqv ▸ perm.mem_iff.mp hx)
  clear perm leg avoid
  induction Q with
  | nil => simp
  | cons a S ih =>
    cases S with
    | nil => simp
    | cons x T =>
      have pair := List.chain'_cons.mp guard
      exact List.chain'_cons.mpr ⟨allowed_edge i _ _ (outside _ (.head _)) (outside _ (.tail _ (.head _))) pair.1,
        ih pair.2 (fun b hb=>outside b (.tail _ hb))⟩

private theorem needs_spare (i : Bool) {Q : List V} (perm : Q.Perm original) (law : EdgeChain G Q)
    {v : V} (hd : Q.head?=some v) (sees : G v h=true) (cost : offThetaCost Q≤2) :
    Uses Q (banLeft i) (banRight i) := by
  by_contra absent
  have leg := row_masked i perm law absent
  have p := (perm.map lab).trans (by decide +kernel : (original.map lab).Perm pool)
  have head : (Q.map lab).head?=some (lab v) := by simp [List.head?_map,hd]
  obtain ⟨S,form⟩ := List.head?_eq_some_iff.mp head
  have budget : costFrom (lab v) S≤2 := by simpa only [offThetaCost,form] using cost
  rw [form] at p leg
  have size := p.length_eq
  have len : S.length=108 := by change S.length+1=109 at size; omega
  have bits : ∀j,(bitMask (pool.erase (lab v))).testBit j=true ↔ j∈S := by
    intro j
    rw [bitMask_spec]
    simpa using ((p.erase (lab v)).mem_iff (a:=j)).symm
  have nd := p.nodup_iff.mpr (by decide +kernel : pool.Nodup)
  have got := viable_of_path i (hint:=[]) nd bits leg budget
  rw [len] at got
  exact Bool.noConfusion ((no_routes i (lab v) (root_label v sees)).symm.trans got)

/-- In any order of all 109 vertices read from an end that sees the hole,
a budget of two edges outside the original theta forces both specified
edges. No restrictions on how the order was obtained are required. -/
theorem required_pair {Q : List V} (perm : Q.Perm original) (law : EdgeChain G Q)
    {v : V} (hd : Q.head?=some v) (sees : G v h=true) (cost : offThetaCost Q≤2) :
    Uses Q (vtx 15) (vtx 75) ∧ Uses Q (vtx 16) (vtx 17) :=
  ⟨needs_spare false perm law hd sees cost,needs_spare true perm law hd sees cost⟩

/-- The edge set of the initial spanning theta is the reference order
together with its two crossed chords. -/
def thetaSupport : Finset (Sym2 V) :=
  (edges original).toFinset ∪ {s(vtx 67,vtx 68),s(vtx 17,vtx 97)}

theorem offThetaCost_eq (Q : List V) :
    offThetaCost Q = ((edges Q).filter fun a=>a∉thetaSupport).card := by
  induction Q with
  | nil => rfl
  | cons a S ih =>
    cases S with
    | nil => rfl
    | cons b S =>
      have mem : s(a,b)∈thetaSupport ↔ lab b∈base (lab a) := by
        simp only [thetaSupport,Finset.mem_union,Multiset.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
        exact (theta_table a b).symm
      change (if lab b∈base (lab a) then 0 else 1)+offThetaCost (b::S)=_
      rw [ih]
      change _=(((s(a,b)::ₘedges (b::S))).filter _).card
      by_cases yes : lab b∈base (lab a)
      · simp [yes,mem.mpr yes]
      · have neg : s(a,b)∉thetaSupport := fun h=>yes (mem.mp h)
        rw [Multiset.filter_cons_of_pos (p:=fun k=>k∉thetaSupport) _ neg]
        simp [yes,Nat.add_comm]

/-- At least two distinct edges beyond the theta are necessary at the
instant of exposure, regardless of earlier rotations or exchanges. -/
theorem exposed_cost_lower_bound {Q : List V} (perm : Q.Perm original) (law : EdgeChain G Q)
    {v : V} (hd : Q.head?=some v) (sees : G v h=true) : 2≤offThetaCost Q := by
  by_contra small
  obtain ⟨one,two⟩ := required_pair perm law hd sees (by omega)
  let M := (edges Q).filter fun a=>a∉thetaSupport
  have pair : ({s(vtx 15,vtx 75),s(vtx 16,vtx 17)} : Finset (Sym2 V)) ⊆ M.toFinset := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|other
    · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨one,by decide +kernel⟩)
    · rcases Finset.mem_singleton.mp other with rfl
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨two,by decide +kernel⟩)
  have bound := (Finset.card_le_card pair).trans (Multiset.toFinset_card_le _)
  have eqc : ({s(vtx 15,vtx 75),s(vtx 16,vtx 17)} : Finset (Sym2 V)).card=2 := by decide +kernel
  exact small (by rw [offThetaCost_eq]; exact eqc ▸ bound)

theorem direct_exact_budget : offThetaCost directOrder.reverse=2 ∧
    offThetaCost directOrder=2 ∧
    ¬Uses original (vtx 15) (vtx 75) ∧ ¬Uses original (vtx 16) (vtx 17) := by unfold Uses; decide +kernel

end CubicTrap.HaarPentagon.LongTail110.FirstRow
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.direct_two_edge_repair
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.required_pair
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.exposed_cost_lower_bound
