import SwitchHinges
import SwitchSingle

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
open private CubicTrap.ExchangeGeometry.endsOf CubicTrap.ExchangeGeometry.incidences
  CubicTrap.ExchangeGeometry.incidence_balance CubicTrap.ExchangeGeometry.LegalEdge
  CubicTrap.ExchangeGeometry.edge_legal CubicTrap.ExchangeGeometry.pair_legal from PentDifference
open private CubicTrap.SwitchGeometry.inc_mem from SwitchHinges
open private CubicTrap.PentagonFactor.list_of_edges from PentagonRigidity
variable {α : Type} {e : α → α → Bool}

theorem reverse_run {n : ℕ} {p q : List α} (run : Rotations e n p q) :
    Rotations e n p.reverse q.reverse := by
  induction run with
  | start => exact .start
  | right _ m ih => exact .left ih (by simpa using m)
  | left _ m ih => simpa only [List.reverse_reverse] using Rotations.right ih m

/-- The target ordering is taken up to reversal. -/
def UpTo (e : α → α → Bool) (n : ℕ) (p q : List α) :=
  Rotations e n p q ∨ Rotations e n p q.reverse

theorem UpTo.trans {n k p q r} (h : UpTo e n p q) (g : UpTo e k q r) : UpTo e (n+k) p r := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (h.trans g)
  · exact .inr (h.trans g)
  · exact .inr (h.trans (reverse_run g))
  · exact .inl (by simpa only [List.reverse_reverse] using h.trans (reverse_run g))

theorem UpTo.flip_source {n p q} (h : UpTo e n p.reverse q) : UpTo e n p q := by
  rcases h with h|h
  · exact .inr (by simpa only [List.reverse_reverse] using reverse_run h)
  · exact .inl (by simpa only [List.reverse_reverse] using reverse_run h)

theorem UpTo.flip_target {n p q} (h : UpTo e n p q.reverse) : UpTo e n p q := by
  rcases h with h|h
  · exact .inr h
  · exact .inl (by simpa only [List.reverse_reverse] using h)

private theorem root_unit (sym : ∀ a b, e a b=true → e b a=true)
    {p q : List α} {h : α} (nd : p.Nodup) (perm : p.Perm q) (budget : AtMost 1 p q)
    (legal : q.Chain' (fun u v => e u v=true)) (ph : p.head?=some h) (qh : q.head?=some h) :
    ∃ n ≤ 1, Rotations e n p q := by
  classical
  obtain ⟨a,pa⟩ : ∃ a, p.getLast?=some a := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by rintro rfl; simp at ph))
  obtain ⟨c,qc⟩ : ∃ c, q.getLast?=some c := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by rintro rfl; simp at qh))
  obtain ⟨shared,r,t,pr,qt,br,bt⟩ := budget
  have same (ee : edges p=edges q) : ∃ n ≤ 1, Rotations e n p q := by
    have eqv := CubicTrap.PentagonFactor.list_of_edges nd (perm.nodup_iff.mp nd) perm (ph.trans qh.symm) ee
    exact ⟨0,by decide,eqv ▸ Rotations.start⟩
  have eqcard : r.card=t.card := by
    have hp := congrArg Multiset.card pr
    have hq := congrArg Multiset.card qt
    simp only [edges_card,Multiset.card_add,perm.length_eq] at hp hq
    omega
  by_cases rz : r.card=0
  · exact same (by simpa [Multiset.card_eq_zero.mp rz,Multiset.card_eq_zero.mp (eqcard ▸ rz),pr] using qt.symm)
  obtain ⟨u,ru⟩ := Multiset.card_eq_one.mp (show r.card=1 by omega)
  obtain ⟨v,tv⟩ := Multiset.card_eq_one.mp (show t.card=1 by omega)
  have bal := CubicTrap.ExchangeGeometry.incidence_balance perm pr qt
  have endsP : endBag p={h}+{a} := by simp [endBag,ph,pa]
  have endsQ : endBag q={h}+{c} := by simp [endBag,qh,qc]
  rw [endsP,endsQ] at bal
  have tiny : CubicTrap.ExchangeGeometry.incidences r + {a} = CubicTrap.ExchangeGeometry.incidences t + {c} := by
    apply add_left_cancel (a:=({h} : Multiset α))
    convert bal using 1 <;> simp only [add_assoc,add_comm,add_left_comm]
  by_cases eqv : a=c
  · subst c
    have eqi := add_right_cancel tiny
    rw [ru,tv] at eqi
    have equal : u=v := by
      induction u using Sym2.inductionOn with | _ u x =>
        induction v using Sym2.inductionOn with | _ v z =>
          change ({u}+{x} : Multiset α)=({v}+{z}) at eqi
          have uv : u=v ∨ u=z := by
            have hm : u∈({v}+{z} : Multiset α) := eqi ▸ (show u∈({u}+{x} : Multiset α) by simp)
            simpa using hm
          rcases uv with rfl|rfl
          · exact congrArg (fun k => s(u,k)) (Multiset.singleton_inj.mp (add_left_cancel eqi))
          · rw [add_comm ({v} : Multiset α) {u}] at eqi
            have xv : x=v := Multiset.singleton_inj.mp (add_left_cancel eqi)
            simp [xv,Sym2.eq_swap]
    exact same (by rw [pr,qt,ru,tv,equal])
  · have ha : a ∈ CubicTrap.ExchangeGeometry.incidences t := by
      have hm : a∈CubicTrap.ExchangeGeometry.incidences t + {c} := tiny ▸ (show a∈CubicTrap.ExchangeGeometry.incidences r + {a} by simp)
      simpa [eqv] using hm
    have hc : c ∈ CubicTrap.ExchangeGeometry.incidences r := by
      have hm : c∈CubicTrap.ExchangeGeometry.incidences r + {a} := tiny.symm ▸ (show c∈CubicTrap.ExchangeGeometry.incidences t + {c} by simp)
      simpa [Ne.symm eqv] using hm
    obtain ⟨x,hx⟩ := (CubicTrap.SwitchGeometry.inc_mem r).mp hc
    obtain ⟨y,hy⟩ := (CubicTrap.SwitchGeometry.inc_mem t).mp ha
    rw [ru,Multiset.mem_singleton] at hx
    rw [tv,Multiset.mem_singleton] at hy
    subst u; subst v
    rw [ru,tv] at tiny
    change ({c}+{x}+{a} : Multiset α)={a}+{y}+{c} at tiny
    have xy : x=y := by
      apply Multiset.singleton_inj.mp
      apply add_left_cancel (a:=({c}+{a} : Multiset α))
      convert tiny using 1 <;> simp only [add_assoc,add_left_comm,add_comm]
    subst y
    have ax : Uses q a x := by simp [Uses,qt,tv]
    have balance : edges p+{s(a,x)}=edges q+{s(c,x)} := by rw [pr,qt,ru,tv]; simp only [add_assoc,add_comm,add_left_comm]
    exact ⟨1,le_rfl,.right .start (single_root_move nd perm (ph.trans qh.symm) pa qc eqv balance (uses_legal sym legal ax))⟩

theorem unit_share (sym : ∀ a b, e a b=true → e b a=true)
    {p q : List α} {h : α} (nd : p.Nodup) (perm : p.Perm q) (budget : AtMost 1 p q)
    (legal : q.Chain' (fun u v => e u v=true)) (ph : IsEnd p h) (qh : IsEnd q h) :
    ∃ n ≤ 1, UpTo e n p q := by
  have base {r : List α} (hn : r.Nodup) (hperm : r.Perm q) (b : AtMost 1 r q)
      (head : r.head?=some h) : ∃ n ≤ 1, UpTo e n r q := by
    rcases qh with first|last
    · obtain ⟨n,lim,rot⟩ := root_unit sym hn hperm b legal head first
      exact ⟨n,lim,.inl rot⟩
    · obtain ⟨n,lim,rot⟩ := root_unit sym hn (hperm.trans (List.reverse_perm _).symm)
        (by simpa only [AtMost,reverse_edges] using b)
        (List.chain'_reverse.mpr (legal.imp (fun u v => sym u v))) head (by simpa using last)
      exact ⟨n,lim,.inr rot⟩
  rcases ph with first|last
  · exact base nd perm budget first
  · obtain ⟨n,lim,rot⟩ := base (List.nodup_reverse.mpr nd) ((List.reverse_perm _).trans perm)
      (by simpa only [AtMost,reverse_edges] using budget) (by simpa using last)
    exact ⟨n,lim,rot.flip_source⟩

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.unit_share
