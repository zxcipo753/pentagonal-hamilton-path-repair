import PentDifference
import PentMatchingMove

namespace CubicTrap.ExchangeGeometry
open SharpRepair PosaExchange
open private endsOf incidences incidence_balance edge_legal pair_legal from PentDifference
variable {α : Type}

/-- Isolate the edge at a specified endpoint among two unordered edges. -/
private theorem split_port {r : Multiset (Sym2 α)} (two : r.card = 2)
    {u : α} (mem : u ∈ incidences r) :
    ∃ a f, r = {s(u,a)} + {f} := by
  obtain ⟨e,f,rfl⟩ := Multiset.card_eq_two.mp two
  induction e using Sym2.inductionOn with | _ a b =>
    induction f using Sym2.inductionOn with | _ c d =>
      change u ∈ (([a,b,c,d] : List α) : Multiset α) at mem
      simp only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact ⟨b,s(c,d),rfl⟩
      · exact ⟨a,s(c,d),by simp [Sym2.eq_swap]⟩
      · exact ⟨d,s(a,b),by exact Multiset.cons_swap ..⟩
      · exact ⟨c,s(a,b),by rw [show s(c,u) = s(u,c) from Sym2.eq_swap]; exact Multiset.cons_swap ..⟩

private theorem residual {a c : α} {red blue : Sym2 α}
    (bal : endsOf red + {c} = endsOf blue + {a}) (diff : a ≠ c) :
    ∃ b, red = s(a,b) ∧ blue = s(b,c) := by
  induction red using Sym2.inductionOn with | _ u v =>
    induction blue using Sym2.inductionOn with | _ w t =>
      change (([u,v,c] : List α) : Multiset α) = ↑[w,t,a] at bal
      have hp := List.mem_permutations'.mpr (Multiset.coe_eq_coe.mp bal)
      simp only [List.permutations',List.permutations'Aux,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at hp
      rcases hp with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;>
        first | exact (diff rfl).elim | exact ⟨u,by simp only [Sym2.eq_swap],by simp only [Sym2.eq_swap]⟩ | exact ⟨v,by simp only [Sym2.eq_swap],by simp only [Sym2.eq_swap]⟩

/-- With one endpoint retained, a genuine two-edge exchange in a triangle-free
graph follows one simple alternating trail from the old tip to the new tip.
The edges are listed in traversal order, beginning with an inserted edge. -/
theorem tip_exchange_four {E : α → α → Prop} (sym : Symmetric E)
    (noLoop : ∀ x, ¬ E x x) (noTriangle : ∀ a b c, E a b → E b c → ¬ E c a)
    {p q : List α} {r z y : α} (perm : p.Perm q) (pLegal : p.Chain' E) (qLegal : q.Chain' E)
    (oldEnds : endBag p = {r}+{z}) (newEnds : endBag q = {r}+{y}) (moved : z ≠ y)
    (budget : AtMost 2 p q) (two : ¬ AtMost 1 p q) :
    ∃ (a b c : α) (common : Multiset (Sym2 α)),
      [z,a,b,c,y].Nodup ∧ E z a ∧ E a b ∧ E b c ∧ E c y ∧
      edges p = common + ({s(a,b)}+{s(c,y)}) ∧
      edges q = common + ({s(z,a)}+{s(b,c)}) := by
  classical
  obtain ⟨common,red,blue,hp,hq,bp,bq⟩ := budget
  have cardp := congrArg Multiset.card hp
  have cardq := congrArg Multiset.card hq
  simp only [edges_card,Multiset.card_add,perm.length_eq] at cardp cardq
  have exactR : red.card = 2 := by
    by_contra bad
    exact two ⟨common,red,blue,hp,hq,by omega,by omega⟩
  have exactB : blue.card = 2 := by omega
  have disj (f) (hr : f ∈ red) (hb : f ∈ blue) : False := by
    obtain ⟨rr,er⟩ := Multiset.exists_cons_of_mem hr
    obtain ⟨bb,eb⟩ := Multiset.exists_cons_of_mem hb
    rw [er,Multiset.card_cons] at exactR
    rw [eb,Multiset.card_cons] at exactB
    apply two
    refine ⟨common+{f},rr,bb,?_,?_,by omega,by omega⟩ <;>
      simp [hp,hq,er,eb,Multiset.singleton_add,add_assoc]
  have bal := incidence_balance perm hp hq
  rw [oldEnds,newEnds] at bal
  have noRoot : incidences red + {z} = incidences blue + {y} := by
    apply add_right_cancel (b:={r})
    simpa only [add_assoc,add_comm,add_left_comm] using bal
  have mb : z ∈ incidences blue := by
    have h : z ∈ incidences blue+{y} := noRoot ▸ Multiset.mem_add.mpr (.inr (by simp))
    exact (Multiset.mem_add.mp h).resolve_right (by simpa using moved)
  have mr : y ∈ incidences red := by
    have h : y ∈ incidences red+{z} := noRoot.symm ▸ Multiset.mem_add.mpr (.inr (by simp))
    exact (Multiset.mem_add.mp h).resolve_right (by simpa using moved.symm)
  obtain ⟨a,be,blueEq⟩ := split_port exactB mb
  obtain ⟨c,re,redEq⟩ := split_port exactR mr
  have middle : endsOf re + {c} = endsOf be + {a} := by
    rw [redEq,blueEq] at noRoot
    simp only [incidences,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
      Multiset.sum_singleton] at noRoot
    change (({y}+{c}) + endsOf re) + {z} = (({z}+{a}) + endsOf be) + {y} at noRoot
    apply add_right_cancel (b:={y}+{z})
    simpa only [add_assoc,add_comm,add_left_comm] using noRoot
  have ac : a ≠ c := by
    rintro rfl
    have eqEnds := add_right_cancel middle
    have eq : re = be := by
      induction re using Sym2.inductionOn with | _ a b =>
        induction be using Sym2.inductionOn with | _ u v =>
          change (([a,b] : List α) : Multiset α) = ↑[u,v] at eqEnds
          have pairs := List.mem_permutations'.mpr (Multiset.coe_eq_coe.mp eqEnds)
          simp only [List.permutations',List.permutations'Aux,List.flatMap_cons,List.flatMap_nil,
            List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
            List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at pairs
          rcases pairs with pair|pair <;> obtain ⟨rfl,rfl⟩ := pair <;> simp [Sym2.eq_swap]
    exact disj re (by simp [redEq]) (by simp [blueEq,eq])
  obtain ⟨b,hr,hb⟩ := residual middle ac
  rw [hr] at redEq
  rw [hb] at blueEq
  have redLegal {e} (h : e ∈ red) := edge_legal pLegal (hp ▸ Multiset.mem_add.mpr (.inr h))
  have blueLegal {e} (h : e ∈ blue) := edge_legal qLegal (hq ▸ Multiset.mem_add.mpr (.inr h))
  have za : E z a := pair_legal sym (blueLegal (by simp [blueEq]))
  have ab : E a b := pair_legal sym (redLegal (by simp [redEq]))
  have bc : E b c := pair_legal sym (blueLegal (by simp [blueEq]))
  have cy : E c y := sym (pair_legal sym (redLegal (by simp [redEq]) ) : E y c)
  have zb : z ≠ b := by
    rintro rfl; exact disj s(a,z) (by simp [redEq]) (by simp [blueEq,Sym2.eq_swap])
  have by' : b ≠ y := by
    rintro rfl; exact disj s(c,b) (by simp [redEq,Sym2.eq_swap]) (by simp [blueEq,Sym2.eq_swap])
  have zc : z ≠ c := by rintro rfl; exact noTriangle _ _ _ za ab bc
  have ay : a ≠ y := by rintro rfl; exact noTriangle _ _ _ ab bc cy
  have ne {a b} (h : E a b) : a ≠ b := fun eqv => noLoop _ (eqv ▸ h)
  exact ⟨a,b,c,common,by simp [List.nodup_cons,ne za,zb,zc,moved,ne ab,ac,ay,ne bc,by',ne cy],
    za,ab,bc,cy,by rw [hp,redEq,show s(y,c) = s(c,y) from Sym2.eq_swap,add_comm ({s(c,y)} : Multiset (Sym2 α))],
    by rw [hq,blueEq]⟩

end CubicTrap.ExchangeGeometry
#print axioms CubicTrap.ExchangeGeometry.tip_exchange_four
