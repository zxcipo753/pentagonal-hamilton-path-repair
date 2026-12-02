import TransferReceiver110
import TransferOrdersData
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange SharpRepair Alternating PentagonFactor RootMoves
open WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
open private CubicTrap.Alternating.join_edges from ExchangeAfter
private abbrev v := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev r : ZMod 11 := 4
private abbrev F := frame r
private abbrev cut := withoutEdge (adj r) f (mate r f)
private abbrev Vtx := Vertex 11
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private def ord (i : Fin 10) : List Vtx := donorOrders[i.val]!
private def middle (i : Fin 10) : Fin 10 := ![0,4,3,4,4,7,5,7,7,8] i
private def dst (i : Fin 10) : Fin 10 := ![0,4,4,4,4,7,7,7,7,7] i
private def pre (U : List Vtx) := U.take (U.idxOf (v 19))
private def post (U : List Vtx) := U.drop (U.idxOf (v 19)+1)

private theorem two_steps {a b c : List Vtx} (first : a=b ∨ b∈rightMoves cut a)
    (second : b=c ∨ c∈rightMoves cut b) :
    Rooted cut a c ∧ ∃n≤2, Rotations cut n a c := by
  rcases first with rfl|uv <;> rcases second with rfl|vw
  · exact ⟨.refl,0,by decide,.start⟩
  · exact ⟨.tail .refl vw,1,by decide,.right .start vw⟩
  · exact ⟨.tail .refl uv,1,by decide,.right .start uv⟩
  · exact ⟨.tail (.tail .refl uv) vw,2,by decide,.right (.right .start uv) vw⟩

private theorem locate {U : List Vtx} (listed : U∈donorOrders) : ∃i, ord i=U := by
  have eqn : donorOrders=List.ofFn ord := by decide +kernel
  exact List.mem_ofFn.mp (eqn ▸ listed)

/-- A protected donor preparation of length at most two suffices in all ten
orders. It leaves the receiving arm untouched. -/
theorem listed_preparation {U : List Vtx} (listed : U∈donorOrders) :
    ∃ A B : List Vtx, Rooted cut U (A++v 19::B) ∧
      (∃n≤2, Rotations cut n U (A++v 19::B)) ∧
      A.head?=some (v 75) ∧ A.getLast?=some (v 18) ∧ v 15∈B := by
  obtain ⟨i,rfl⟩:=locate listed
  have table : ∀ i : Fin 10,
      (ord i=ord (middle i) ∨ ord (middle i)∈rightMoves cut (ord i)) ∧
      (ord (middle i)=ord (dst i) ∨ ord (dst i)∈rightMoves cut (ord (middle i))) := by decide +kernel
  have form : ∀i : Fin 10, let U:=ord (dst i)
      U=pre U++v 19::post U ∧ (pre U).head?=some (v 75) ∧
      (pre U).getLast?=some (v 18) ∧ v 15∈post U := by decide +kernel
  obtain ⟨route,cnt⟩ := two_steps (table i).1 (table i).2
  exact ⟨_,_,(form i).1 ▸ route,(form i).1 ▸ cnt,(form i).2⟩

private theorem listed_shape {U : List Vtx} (listed : U∈donorOrders) :
    U.Perm (before.take 60) ∧ U.head?=some (v 75) ∧ EdgeChain (adj r) U ∧
    ¬Uses U f (mate r f) := by
  obtain ⟨i,rfl⟩:=locate listed
  have facts : ∀i : Fin 10, (ord i).Perm (before.take 60) ∧ (ord i).head?=some (v 75) ∧
    (ord i).Chain' (fun x y => adj r x y=true) ∧ s(f,mate r f)∉edges (ord i) := by decide +kernel
  exact facts i

/-- Every catalogue donor order repairs with every legal receiving order on
the prepared support rooted at 77. The same matching-edge guard is available. -/
theorem listed_support_repair {U V : List Vtx} (listed : U∈donorOrders)
    (perm : V.Perm (before.drop 61)) (head : V.head?=some (v 77)) (leg : EdgeChain (adj r) V) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 (U.reverse++(v 76::V)) := by
  obtain ⟨A,B,donor,_,au,ay,w⟩ := listed_preparation listed
  obtain ⟨up,uh,ul,us⟩ := listed_shape listed
  have cutAt : before.take 60 ++ v 76 :: before.drop 61=before := by decide +kernel
  have full : (U.reverse++v 76::V).Perm before := cutAt ▸
    (((List.reverse_perm U).trans up).append (perm.cons (v 76)))
  have span : ∀t,t∈before ↔ t≠h := by decide +kernel
  have lastU : U.reverse.getLast?=some (v 75) := by simpa using uh
  have xV : EdgeChain (adj r) (v 76::V) := by
    apply List.chain'_cons'.mpr
    refine ⟨?_,leg⟩
    intro t ht
    simp [head] at ht
    subst t
    decide +kernel
  have fullLeg : EdgeChain (adj r) (U.reverse++v 76::V) := by
    apply List.chain'_append.mpr
    refine ⟨List.chain'_reverse.mpr (ul.imp (fun _ _ ed => F.symm _ _ ed)),xV,?_⟩
    intro a ha b hb
    simp [lastU] at ha
    simp at hb
    subst a;subst b;decide +kernel
  have vabs : f∉V := fun mem => (show f∉before.drop 61 by decide +kernel) (perm.mem_iff.mp mem)
  have xvEdge : edges (v 76::V)={s(v 76,v 77)}+edges V := by
    simpa [edges] using CubicTrap.Alternating.join_edges (a:=[v 76]) (b:=V) rfl head
  have safe : ¬Uses (U.reverse++v 76::V) f (mate r f) := by
    unfold Uses
    rw [CubicTrap.Alternating.join_edges lastU (show (v 76::V).head?=some (v 76) from rfl),
        reverse_edges,xvEdge]
    simp only [Multiset.mem_add,Multiset.mem_singleton]
    rintro ((used|left)|right|used)
    · exact us used
    · exact (show s(f,mate r f)≠s(v 75,v 76) by decide +kernel) left
    · exact (show s(f,mate r f)≠s(v 76,v 77) by decide +kernel) right
    · exact vabs (uses_mem used)
  have own : F.mate (v 75)∈v 19::B := by
    rw [show F.mate (v 75)=v 15 by decide +kernel]
    exact .tail _ w
  apply transfer_completes (graph r) F U V A B V (P:=U.reverse++(v 76::V))
    (u:=v 75) (y:=v 18) (q:=v 19) (z:=v 89) (f:=f)
    (fun _ _ => Iff.rfl) (full.nodup_iff.mpr (by decide +kernel)) fullLeg
    (fun t => full.mem_iff.trans (span t)) (by decide +kernel) .start safe au ay
    (by decide +kernel) own donor .refl (forced_contact_110 perm head leg)
  · rw [head]
    decide +kernel
  · decide +kernel
  · decide +kernel
end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.listed_preparation
#print axioms CubicTrap.HaarPentagon.Transfer110.listed_support_repair
