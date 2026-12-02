import HaarPuncturedCycle
import HoleFullProtocol
import CostBounds
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating

/-- For equal-length orderings, bounding the edges deleted from a
vertex-simple ordering also bounds the edges inserted in its place. -/
theorem atMost_of_exceptional_edges {α : Type} {a b : List α}
    (nd : a.Nodup) (len : a.length=b.length) (exceptional : Multiset (Sym2 α))
    (cover : ∀ f, f∈edges a → f∉edges b → f∈exceptional) :
    AtMost exceptional.card a b := by
  classical
  let u := edges a
  let v := edges b
  let c := u ∩ v
  have d₁ : u=c+(u-v) := by rw [add_comm]; exact (Multiset.sub_add_inter u v).symm
  have d₂ : v=c+(v-u) := by
    dsimp [c]
    rw [Multiset.inter_comm, add_comm]; exact (Multiset.sub_add_inter v u).symm
  have simple : u.Nodup := edges_nodup nd
  have cap : u-v≤exceptional := by
    apply (Multiset.le_iff_subset (Multiset.nodup_of_le (Multiset.sub_le_self u v) simple)).mpr
    intro f hf
    obtain ⟨inside,out⟩ := (Multiset.mem_sub_of_nodup simple).mp hf
    exact cover f inside out
  have bound := Multiset.card_le_card cap
  have same : u.card=v.card := by simp only [u,v,edges_card,len]
  have lhs : u.card=c.card+(u-v).card := (congrArg Multiset.card d₁).trans (Multiset.card_add ..)
  have rhs : v.card=c.card+(v-u).card := (congrArg Multiset.card d₂).trans (Multiset.card_add ..)
  exact ⟨c,u-v,v-u,d₁,d₂,bound,by omega⟩
end CubicTrap.PentagonFactor

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating PentagonFactor HoleSubdivision.HoleGraph
variable {p : ℕ} [Fact p.Prime]

/-- The reference target retains the very same pre-exchange ordering Q;
its first vertex immediately permits extension. -/
theorem reference_head_target (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) (h : Vertex p)
    {Q : List (Vertex p)} (qn : Q.Nodup) (qs : ∀v,v∈Q ↔ v≠h)
    (E₁ E₂ : Sym2 (Vertex p))
    (except : ∀ x y, Uses Q x y → ¬ReferenceEdge r i x y → s(x,y)=E₁ ∨ s(x,y)=E₂) :
    ∃ s, Q.Perm s ∧ AtMost 2 Q s ∧ s.Chain' (graph r).Adj ∧
      ∃ z,s.head?=some z ∧ (graph r).Adj h z := by
  classical
  obtain ⟨s,sn,ss,sl,used,z,hd,touch⟩ := punctured_reference r ord i h
  have sh : Q.Perm s := (List.perm_ext_iff_of_nodup qn sn).mpr (fun x => (qs x).trans (ss x).symm)
  have budget : AtMost 2 Q s := by
    let F : Multiset (Sym2 (Vertex p)) := {E₁}+{E₂}
    have bound := atMost_of_exceptional_edges qn sh.length_eq F (by
      intro e
      induction e using Sym2.inductionOn with | _ x y =>
        intro member missing
        have present : Uses Q x y := member
        have beyond : ¬ReferenceEdge r i x y := fun inside =>
          missing ((used x y).mpr ⟨inside,(qs x).mp (uses_mem present),(qs y).mp (uses_mem_right present)⟩)
        simpa [F] using except x y present beyond)
    simpa [F] using bound
  exact ⟨s,sh,budget,sl,z,hd,touch⟩

/-- An ordering with at most two exceptional edges has an exposed
target of a single two-edge exchange, with no subsequent rotation. -/
theorem reference_target (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) (h : Vertex p)
    {Q : List (Vertex p)} (qn : Q.Nodup) (qs : ∀v,v∈Q ↔ v≠h) (E₁ E₂ : Sym2 (Vertex p))
    (except : ∀ x y, Uses Q x y → ¬ReferenceEdge r i x y → s(x,y)=E₁ ∨ s(x,y)=E₂) :
    ∃ s, Q.Perm s ∧ AtMost 2 Q s ∧ s.Chain' (graph r).Adj ∧
      ∃ z,IsEnd s z ∧ (graph r).Adj z h := by
  obtain ⟨s,perm,budget,chain,z,hd,touch⟩ := reference_head_target r ord i h qn qs E₁ E₂ except
  exact ⟨s,perm,budget,chain,z,.inl hd,touch.symm⟩

/-- A reachable ordering with at most two named edges outside the reference
cycle can be exchanged directly for the punctured reference path and extended. -/
theorem reference_exchange (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) (h : Vertex p)
    {P Q : List (Vertex p)} (nd : P.Nodup) (support : ∀ v,v∈P ↔ v≠h)
    (before : Reach (adj r) P Q) (E₁ E₂ : Sym2 (Vertex p))
    (except : ∀ x y, Uses Q x y → ¬ReferenceEdge r i x y → s(x,y)=E₁ ∨ s(x,y)=E₂) :
    ExchangeRepair (graph r) h 2 P := by
  classical
  have perm := reach_perm before
  have qn := perm.nodup_iff.mpr nd
  have qs (x) : x∈Q ↔ x≠h := perm.mem_iff.trans (support x)
  obtain ⟨s,sh,budget,sl,z,hd,touch⟩ := reference_head_target r ord i h qn qs E₁ E₂ except
  have sn := sh.nodup_iff.mp qn
  have ss (x) : x∈s ↔ x≠h := sh.mem_iff.symm.trans (qs x)
  have edgeEq : edge (graph r)=adj r := by
    funext x y
    by_cases old : (graph r).Adj x y
    · have yes : adj r x y=true := old
      simp [edge,old,yes]
    · have no : adj r x y=false := Bool.eq_false_iff.mpr old
      simp [edge,old,no]
  refine ⟨Q,s,edgeEq.symm ▸ before,sh,budget,sl,s,h::s,.start,.inl rfl,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun mem => (ss h).mp mem rfl,sn⟩
  · obtain ⟨t,eqv⟩ := List.head?_eq_some_iff.mp hd
    subst s
    exact List.chain'_cons.mpr ⟨touch,sl⟩
  · intro x
    by_cases hit : x=h
    · simp [hit]
    · exact List.mem_cons_of_mem _ ((ss x).mpr hit)
end CubicTrap.HaarPentagon
#print axioms CubicTrap.PentagonFactor.atMost_of_exceptional_edges
#print axioms CubicTrap.HaarPentagon.reference_target
#print axioms CubicTrap.HaarPentagon.reference_exchange
