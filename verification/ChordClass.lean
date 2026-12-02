import ChordFork
import AnchorRecut
import PrefixSwitch

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
variable {α : Type} {e : α → α → Bool}

/-- The first added edge of an oriented two-edge switch is za. -/
def Via (p q : List α) (z a : α) : Prop :=
  ∃ b c y, q.getLast?=some y ∧ Nonempty (Fork p q z a b c y)

theorem select_chord (sym : ∀ u v, e u v=true → e v u=true) (ir : ∀ z, e z z=false)
    (tri : ∀ a b c, e a b=true → e b c=true → ¬ e c a=true)
    {p q : List α} {r z back : α} (nd : p.Nodup) (lp : p.Chain' (fun u v => e u v=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z)
    (qr : q∈RootedTargets (fun u v => e u v=true) p r z)
    (pred : Uses p z back) : ∃ a, e z a=true ∧ a≠back ∧ Via p q z a := by
  obtain ⟨pm,lq,qh,⟨y,qy,zy⟩,cost,two⟩ := qr
  obtain ⟨a,b,c,K,distinct,za,_,_,_,pe,qe⟩ := tip_exchange_four (r:=r)
    (fun {_ _} h => sym _ _ h) (fun t h => by rw [ir] at h; contradiction) tri pm lp lq
    (by simp [endBag,ph,pz]) (by simp [endBag,qh,qy]) zy cost two
  let f : Fork p q z a b c y := ⟨K,distinct,pe,qe⟩
  exact ⟨a,za,(fun eqv => (f.chords_unused (pm.nodup_iff.mp nd)).1 (eqv ▸ pred)),b,c,y,qy,⟨f⟩⟩

/-- Two genuinely new targets using the same first chord coincide or are
one rooted rotation apart. The bound refers to targets after the exchange. -/
theorem chord_equivalent (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e)
    {p q t : List α} {r z a : α} (nd : p.Nodup) (lp : p.Chain' (fun u v => e u v=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z)
    (qr : q∈RootedTargets (fun u v => e u v=true) p r z)
    (tr : t∈RootedTargets (fun u v => e u v=true) p r z)
    (outQ : ¬∃ n, UpTo e n p q) (outT : ¬∃ n, UpTo e n p t)
    (qa : Via p q z a) (ta : Via p t z a) : q=t ∨ t∈rightMoves e q := by
  obtain ⟨pq,lq,qh,_⟩ := qr
  obtain ⟨pt,lt,th,_⟩ := tr
  obtain ⟨b,c,y,qy,⟨f⟩⟩ := qa
  obtain ⟨b',c',y',ty,⟨g⟩⟩ := ta
  obtain rfl := unique_second f g sym sub nd pq pt lp lq lt ph pz qh qy th ty outQ outT
  have nr : b≠r := by
    rintro rfl
    obtain ⟨n,_,rot⟩ := tip_root_middle sym nd pq lq ph pz qh f.distinct
      (by simpa only [add_assoc] using f.oldEdges) (by simpa only [add_assoc] using f.newEdges)
      (uses_legal sym lq (by simp [Uses,f.newEdges])) (uses_legal sym lq (by simp [Uses,f.newEdges]))
    exact outQ ⟨n,rot⟩
  obtain rfl := unique_third f g sym sub nd pq pt lp lq lt ph pz nr
  exact same_prefix_targets nd pq pt qh th qy ty
    (uses_legal sym lp (uses_symm (show Uses p c y by simp [Uses,f.oldEdges])))
    f.oldEdges f.newEdges g.oldEdges g.newEdges

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.chord_equivalent
