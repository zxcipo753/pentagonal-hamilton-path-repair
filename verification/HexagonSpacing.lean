import EvenOccupancyRepair
import HexagonExterior

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange SharpRepair Alternating PentEscape
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

private theorem occupied_edge_adj [Fintype ι] (g : Frame α ι e) {O : Set ι} {x y : ι}
    (ed : s(x,y)∈occupiedEdges g O) : g.quotientGraph.Adj x y := by
  classical
  obtain ⟨k,hk,eqv⟩ := Finset.mem_image.mp ed
  induction k using Sym2.inductionOn with
  | hf a b =>
    have data : s(a,b)∈(g.quotientGraph.induce O).edgeSet := Set.mem_toFinset.mp hk
    have link : g.quotientGraph.Adj a.val b.val := data
    rcases Sym2.eq_iff.mp eqv with h|h
    · exact h.1 ▸ h.2 ▸ link
    · exact h.2 ▸ h.1 ▸ link.symm

private theorem edges_chain (E : ι → ι → Prop) (q : List ι)
    (property : ∀x y,s(x,y)∈edges q → E x y) : q.Chain' E := by
  induction q with
  | nil => trivial
  | cons x q ih =>
    cases q with
    | nil => simp
    | cons y t =>
      apply List.chain'_cons.mpr
      exact ⟨property x y (by simp [edges]),ih (fun a b hab=>property a b (Multiset.mem_add.mpr (.inr hab)))⟩

private theorem spaced_count (E : ι → ι → Prop) (s : Finset ι) [DecidableEq ι]
    (one : ∀x y,E x y → x∈s → y∉s)
    (two : ∀x y z,E x y → E y z → x∈s → z∈s → x=z) :
    ∀q : List ι, q.Nodup → q.Chain' E → 3*(q.filter (·∈s)).length≤q.length+2
  | [],_,_ => by simp
  | [x],_,_ => by by_cases hx : x∈s <;> simp [hx]
  | [x,y],_,lg => by
    by_cases hx : x∈s
    · have hy := one x y (List.chain'_cons.mp lg).1 hx
      simp [hx,hy]
    · by_cases hy : y∈s <;> simp [hx,hy]
  | x::y::z::t,nd,lg => by
    by_cases hx : x∈s
    · obtain ⟨xy,rest⟩ := List.chain'_cons.mp lg
      obtain ⟨yz,last⟩ := List.chain'_cons.mp rest
      have hy := one x y xy hx
      have hz : z∉s := fun h=>(List.nodup_cons.mp nd).1 (by simp [two x y z xy yz hx h])
      have short := spaced_count E s one two t nd.tail.tail.tail last.tail
      simp [hx,hy,hz] at ⊢
      omega
    · have short := spaced_count E s one two (y::z::t) nd.tail lg.tail
      have eqv : ((x::y::z::t).filter (·∈s))=((y::z::t).filter (·∈s)) := by simp only [List.filter_cons]; simp [hx]
      rw [eqv]
      simp only [List.length_cons] at short ⊢
      omega

theorem six_spaced_blocks [Fintype ι] [DecidableEq ι] (g : Frame α ι e) (O S : Set ι)
    (b : Fin 6 → ι) (inj : Function.Injective b) (inc : ∀j,b j∈S)
    (onto : ∀x∈S,∃j,b j=x) (within : ∀j,b j∈O)
    (cycle : ∀j,g.quotientGraph.Adj (b j) (b (j+1))) (floor : 6≤g.quotientGraph.girth)
    (q : List ι) (nd : q.Nodup) (cover : q.toFinset=O.toFinset)
    (residual : (edges q).toFinset=occupiedEdges g O \ occupiedEdges g S) :
    16≤Nat.card O := by
  classical
  let E := fun x y=>g.quotientGraph.Adj x y ∧ s(x,y)∉occupiedEdges g S
  have chain : q.Chain' E := by
    apply edges_chain
    intro x y mem
    have hq := Multiset.mem_toFinset.mpr mem
    rw [residual] at hq
    exact ⟨occupied_edge_adj g (Finset.mem_sdiff.mp hq).1,(Finset.mem_sdiff.mp hq).2⟩
  have one (x y : ι) (xy : E x y) (hx : x∈S.toFinset) : y∉S.toFinset :=
    fun hy=>xy.2 (occupied_edge g (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) xy.1)
  have two (x y z : ι) (xy : E x y) (yz : E y z) (hx : x∈S.toFinset) (hz : z∈S.toFinset) : x=z := by
    obtain ⟨i,rfl⟩ := onto x (Set.mem_toFinset.mp hx)
    obtain ⟨j,rfl⟩ := onto z (Set.mem_toFinset.mp hz)
    have off : ∀k,b k≠y := fun k eqv=>one _ _ xy hx (eqv ▸ Set.mem_toFinset.mpr (inc k))
    exact congrArg b (CycleFlow.hexagon_outside_unique _ floor b inj cycle y off xy.1 yz.1.symm)
  have bound := spaced_count E S.toFinset one two q nd chain
  have values : (q.filter (·∈S.toFinset)).toFinset=Finset.univ.image b := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Set.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · exact fun hx=>onto x hx.2
    · rintro ⟨j,rfl⟩
      refine ⟨List.mem_toFinset.mp ?_,inc j⟩
      rw [cover]
      exact Set.mem_toFinset.mpr (within j)
  have count := congrArg Finset.card values
  rw [List.toFinset_card_of_nodup (nd.filter _),Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at count
  have size := congrArg Finset.card cover
  rw [List.toFinset_card_of_nodup nd,←Set.ncard_eq_toFinset_card'] at size
  change q.length=Nat.card O at size
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.six_spaced_blocks
