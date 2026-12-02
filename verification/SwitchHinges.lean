import PentDifference
import PentagonRigidity

namespace CubicTrap.SwitchGeometry
open PosaExchange SharpRepair Alternating ExchangeGeometry
open private CubicTrap.ExchangeGeometry.endsOf CubicTrap.ExchangeGeometry.incidences
  CubicTrap.ExchangeGeometry.incidence_balance CubicTrap.ExchangeGeometry.LegalEdge
  CubicTrap.ExchangeGeometry.edge_legal CubicTrap.ExchangeGeometry.pair_legal from PentDifference
variable {α : Type}

private theorem inc_mem {a : α} (s : Multiset (Sym2 α)) :
    a ∈ CubicTrap.ExchangeGeometry.incidences s ↔ ∃ x, s(a,x) ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp [CubicTrap.ExchangeGeometry.incidences]
  | cons f s ih =>
    induction f using Sym2.inductionOn with
    | _ u v =>
      change a ∈ CubicTrap.ExchangeGeometry.incidences ({s(u,v)}+s) ↔ _
      rw [show CubicTrap.ExchangeGeometry.incidences ({s(u,v)}+s) = ({u}+{v})+CubicTrap.ExchangeGeometry.incidences s by
        simp [CubicTrap.ExchangeGeometry.incidences,CubicTrap.ExchangeGeometry.endsOf]]
      simp only [Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_cons,ih]
      constructor
      · rintro ((rfl|rfl)|⟨x,hx⟩)
        · exact ⟨v,.inl rfl⟩
        · exact ⟨u,.inl (Sym2.eq_swap ..)⟩
        · exact ⟨x,.inr hx⟩
      · rintro ⟨x,h|h⟩
        · rcases Sym2.eq_iff.mp h with ⟨eqv,_⟩|⟨eqv,_⟩ <;> simp [eqv]
        · exact .inr ⟨x,h⟩

private theorem two_ends {E : α → α → Prop} (sym : Symmetric E) {a b : α} (ab : ¬E a b)
    (f : Multiset (Sym2 α)) (legal : ∀ s∈f, CubicTrap.ExchangeGeometry.LegalEdge E s)
    (small : f.card ≤ 2) (ha : a∈CubicTrap.ExchangeGeometry.incidences f)
    (hb : b∈CubicTrap.ExchangeGeometry.incidences f) (ne : a≠b) :
    ∃ x y, f={s(a,x)}+{s(b,y)} := by
  classical
  obtain ⟨x,hx⟩ := (inc_mem f).mp ha
  obtain ⟨y,hy⟩ := (inc_mem f).mp hb
  have diff : s(a,x) ≠ s(b,y) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨u,_⟩|⟨_,u⟩
    · exact ne u
    · exact ab (u ▸ CubicTrap.ExchangeGeometry.pair_legal sym (legal _ hx))
  obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hx
  rw [hr] at hy small ⊢
  have yr := (Multiset.mem_cons.mp hy).resolve_left diff.symm
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem yr
  rw [ht] at small ⊢
  simp only [Multiset.card_cons] at small
  have zero : t=0 := Multiset.card_eq_zero.mp (by omega)
  exact ⟨x,y,by simp [zero]⟩

/-- When the two endpoint pairs are disjoint and neither pair closes in the
host, a two-edge exchange consists of two hinges: at each pivot the old
edge runs to a new end and the new edge runs to an old end. -/
theorem disjoint_hinges {E F : α → α → Prop} (symE : Symmetric E) (symF : Symmetric F)
    {p q : List α} {a b c d : α} (pp : p.Chain' E) (qq : q.Chain' F) (perm : p.Perm q)
    (budget : AtMost 2 p q) (pa : p.head?=some a) (pb : p.getLast?=some b)
    (qc : q.head?=some c) (qd : q.getLast?=some d)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (oc : ¬ F a b) (nc : ¬ E c d) :
    ∃ shared x y, edges q = shared+{s(a,x)}+{s(b,y)} ∧
      (edges p = shared+{s(c,x)}+{s(d,y)} ∨ edges p = shared+{s(d,x)}+{s(c,y)}) := by
  classical
  obtain ⟨shared,r,t,pr,qt,rc,tc⟩ := budget
  have balance := CubicTrap.ExchangeGeometry.incidence_balance perm pr qt
  have ep : endBag p = {a}+{b} := by simp [endBag,pa,pb]
  have eqv : endBag q = {c}+{d} := by simp [endBag,qc,qd]
  rw [ep,eqv] at balance
  have ha : a ∈ CubicTrap.ExchangeGeometry.incidences t := by
    have h := balance ▸ (show a ∈ CubicTrap.ExchangeGeometry.incidences r + ({a}+{b}) by simp)
    simpa [ac,ad] using h
  have hb : b ∈ CubicTrap.ExchangeGeometry.incidences t := by
    have h := balance ▸ (show b ∈ CubicTrap.ExchangeGeometry.incidences r + ({a}+{b}) by simp)
    simpa [bc,bd] using h
  have hc : c ∈ CubicTrap.ExchangeGeometry.incidences r := by
    have h := balance.symm ▸ (show c ∈ CubicTrap.ExchangeGeometry.incidences t + ({c}+{d}) by simp)
    simpa [ac.symm,bc.symm] using h
  have hd : d ∈ CubicTrap.ExchangeGeometry.incidences r := by
    have h := balance.symm ▸ (show d ∈ CubicTrap.ExchangeGeometry.incidences t + ({c}+{d}) by simp)
    simpa [ad.symm,bd.symm] using h
  obtain ⟨x,y,ht⟩ := two_ends symF oc t
    (fun s hs => CubicTrap.ExchangeGeometry.edge_legal qq (qt ▸ Multiset.mem_add.mpr (.inr hs))) tc ha hb ab
  obtain ⟨z,w,hr⟩ := two_ends symE nc r
    (fun s hs => CubicTrap.ExchangeGeometry.edge_legal pp (pr ▸ Multiset.mem_add.mpr (.inr hs))) rc hc hd cd
  subst t; subst r
  simp only [CubicTrap.ExchangeGeometry.incidences,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton] at balance
  change (({c}+{z}+({d}+{w}))+({a}+{b}) : Multiset α) = ({a}+{x}+({b}+{y}))+({c}+{d}) at balance
  have reduced : ({z}+{w} : Multiset α) = {x}+{y} := by
    apply add_left_cancel (a := ({a}+{b}+{c}+{d} : Multiset α))
    convert balance using 1 <;> simp only [add_assoc,add_left_comm,add_comm]
  have zmem : z=x ∨ z=y := by
    have hm : z ∈ ({x}+{y} : Multiset α) := reduced ▸ (show z ∈ ({z}+{w} : Multiset α) by simp)
    simpa using hm
  refine ⟨shared,x,y,by simpa [add_assoc] using qt,?_⟩
  rcases zmem with rfl|rfl
  · have h : w=y := Multiset.singleton_inj.mp (add_left_cancel reduced)
    subst w; exact .inl (by simpa [add_assoc] using pr)
  · rw [add_comm ({x} : Multiset α) {z}] at reduced
    have h : w=x := Multiset.singleton_inj.mp (add_left_cancel reduced)
    subst w; exact .inr (by simpa only [add_assoc,add_comm,add_left_comm] using pr)

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.disjoint_hinges
