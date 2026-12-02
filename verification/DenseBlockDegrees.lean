import DenseElevenConditions
import PaletteDistance
import LadderDegree
import PentMatchingMove

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Posa PosaExchange Alternating SharpRepair
open private fol_cons fol_mem fol_in fol_out from ElevenAtlasCoverage
open private CubicTrap.PaletteDistance.crossing CubicTrap.PaletteDistance.boundaryCount CubicTrap.PaletteDistance.accounting CubicTrap.PaletteDistance.single from PaletteDistance
open private CubicTrap.Alternating.peel_uses from LadderDegree
open scoped Classical

noncomputable def blockDegree (r : Nat) (P : List Nat) (b : Nat) : Nat :=
  ∑ i : Fin 5, if Used r P (5*b+i.val) then 1 else 0

private def portEdge (r b i : Nat) : Sym2 Nat := s(5*b+i,step r (5*b+i) 2)

private theorem used_iff_pair {P : List Nat} {x y : Nat} :
    Uses P x y ↔ Follows P x y ∨ Follows P y x := by
  induction P with
  | nil => simp [Follows,Uses,edges]
  | cons a T ih =>
    cases T with
    | nil => simp [Follows,Uses,edges]
    | cons b T =>
      rw [CubicTrap.Alternating.peel_uses,fol_cons,fol_cons,ih]
      tauto

private def inBlock (b x : Nat) := decide (x/5=b)

private theorem local_crossing (r : Nat) (hr : r∈[3,4,5,9]) (x y : Nat) (hx : x<110)
    (nb : y∈nbhd r x) (b : Fin 22) :
    (xor (inBlock b.val x) (inBlock b.val y)).toNat =
      ∑ i : Fin 5, if s(x,y)=portEdge r b.val i.val then 1 else 0 := by
  have geo : ∀ (r : Fin 11),(r.val∈[3,4,5,9]) → ∀ (x : Fin 110) (j : Fin 3),
      let y := step r.val x.val j.val
      if j.val=2 then y/5≠x.val/5 ∧ y<110 ∧ y%5=x.val%5 ∧ step r.val y 2=x.val
      else y/5=x.val/5 ∧ y<110 := by decide +kernel
  have rsmall : r<11 := by simp at hr; omega
  have a (v : Nat) (hv : v<110) :=
    geo ⟨r,rsmall⟩ hr ⟨v,hv⟩ (2 : Fin 3)
  have mt {v : Nat} (hv : v<110) :
      step r v 2 /5≠v/5 ∧ step r v 2<110 ∧ step r v 2%5=v%5 ∧ step r (step r v 2) 2=v := a v hv
  have bound (i : Fin 5) : 5*b.val+i.val<110 := by have := b.isLt; have := i.isLt; omega
  have base (i : Fin 5) : (5*b.val+i.val)/5=b.val := by have := i.isLt; omega
  have col (i : Fin 5) : (5*b.val+i.val)%5=i.val := by have := i.isLt; omega
  have classify {v : Nat} (hv : v<110) (j : Fin 5) :
      s(v,step r v 2)=portEdge r b.val j.val ↔
        (v=5*b.val+j.val ∨ step r v 2=5*b.val+j.val) := by
    rw [portEdge,Sym2.eq_iff]
    constructor
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact .inl h
      · exact .inr h
    · rintro (h|h)
      · exact .inl ⟨h,congrArg (fun u=>step r u 2) h⟩
      · exact .inr ⟨(mt hv).2.2.2.symm.trans (congrArg (fun u=>step r u 2) h),h⟩
  have unrim (eqv : y/5=x/5) : ∀i : Fin 5,s(x,y)≠portEdge r b.val i.val := by
    intro i h
    rcases Sym2.eq_iff.mp h with ⟨ax,ay⟩|⟨ax,ay⟩
    · exact (mt (bound i)).1 (by simpa [ax,ay] using eqv)
    · exact (mt (bound i)).1 (by simpa [ax,ay] using eqv.symm)
  have rim (eqv : y/5=x/5) : (xor (inBlock b.val x) (inBlock b.val y)).toNat =
      ∑i : Fin 5,if s(x,y)=portEdge r b.val i.val then 1 else 0 := by
    simp [unrim eqv,inBlock,eqv]
  rcases (show y=step r x 0 ∨ y=step r x 1 ∨ y=step r x 2 by simpa [nbhd] using nb) with h|h|h
  · exact rim (h ▸ (show step r x 0/5=x/5 ∧ _ from geo ⟨r,rsmall⟩ hr ⟨x,hx⟩ 0).1)
  · exact rim (h ▸ (show step r x 1/5=x/5 ∧ _ from geo ⟨r,rsmall⟩ hr ⟨x,hx⟩ 1).1)
  · subst y
    let y := step r x 2
    have xy := mt hx
    let k : Fin 5 := ⟨x%5,Nat.mod_lt _ (by decide)⟩
    have formula (i : Fin 5) :
        s(x,step r x 2)=portEdge r b.val i.val ↔
          (x/5=b.val ∨ step r x 2/5=b.val) ∧ i=k := by
      rw [classify hx]
      constructor
      · rintro (h|h)
        · exact ⟨.inl (h ▸ base i),Fin.ext (by change i.val=x%5; rw [h,col])⟩
        · exact ⟨.inr (h ▸ base i),Fin.ext (by change i.val=x%5; rw [←xy.2.2.1,h,col])⟩
      · rintro ⟨hb,rfl⟩
        change x=5*b.val+x%5 ∨ step r x 2=5*b.val+x%5
        rcases hb with hb|hb
        · left; omega
        · right; omega
    simp_rw [formula]
    by_cases xb : x/5=b.val <;> by_cases yb : step r x 2/5=b.val <;>
      simp_all [inBlock]

private theorem boundary_ports (r : Nat) (hr : r∈[3,4,5,9]) (b : Fin 22) :
    ∀(P : List Nat), (∀x∈P,x<110) → (∀x y,Follows P x y → y∈nbhd r x) →
    CubicTrap.PaletteDistance.boundaryCount (inBlock b.val) P =
      ∑ i : Fin 5, (edges P).count (portEdge r b.val i.val)
  | [],_,_ => by simp [CubicTrap.PaletteDistance.boundaryCount,edges]
  | [_],_,_ => by simp [CubicTrap.PaletteDistance.boundaryCount,edges]
  | x::y::T,small,legal => by
    have ih := boundary_ports r hr b (y::T) (fun z h=>small _ (.tail _ h))
      (fun u v f=>legal u v (fol_cons.mpr (.inr f)))
    have edge := local_crossing r hr x y (small _ (.head _)) (legal x y (fol_cons.mpr (.inl ⟨rfl,rfl⟩))) b
    simp only [CubicTrap.PaletteDistance.boundaryCount,edges,Multiset.countP_add,
      CubicTrap.PaletteDistance.single,Multiset.count_add,Finset.sum_add_distrib,Multiset.count_singleton] at ⊢
    simp only [CubicTrap.PaletteDistance.boundaryCount] at ih
    rw [ih]
    apply congrArg (· + _)
    simpa [CubicTrap.PaletteDistance.crossing,eq_comm] using edge

/-- A nonterminal pentagon has an even number of used matching ports. -/
theorem degree_parity {r hh miss d : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (h : Physical r hh miss P) (last : P.getLast?=some d) (b : Fin 22) :
    (blockDegree r P b.val + (if 0=b.val then 1 else 0) + (if d/5=b.val then 1 else 0)) % 2 = 0 := by
  classical
  have k := boundary_ports r hr b P (fun x hx=>(h.span _ |>.mp hx).1) h.legal
  have nd := CubicTrap.PentagonFactor.edges_nodup h.nodup
  have cnt (i : Fin 5) : (edges P).count (portEdge r b.val i.val) =
      (if Used r P (5*b.val+i.val) then 1 else 0) := by
    by_cases v : Used r P (5*b.val+i.val)
    · rw [if_pos v]
      exact Multiset.count_eq_one_of_mem nd (used_iff_pair.mpr v)
    · rw [if_neg v,Multiset.count_eq_zero]
      exact fun mem=>v (used_iff_pair.mp mem)
  simp_rw [cnt] at k
  have id := CubicTrap.PaletteDistance.accounting (inBlock b.val) P
  rw [k] at id
  have ep : PaletteDistance.tips (inBlock b.val) P = (if 0=b.val then 1 else 0)+(if d/5=b.val then 1 else 0) := by
    simp only [PaletteDistance.tips,h.head,last,Option.map_some,Option.getD_some,inBlock,Nat.zero_div]
    by_cases z : 0=b.val <;> by_cases w : d/5=b.val <;> simp [z,w] <;> omega
  rw [ep] at id
  unfold blockDegree
  omega

private theorem degree_le_three (r : Nat) (P : List Nat) (b : Nat) (i j : Fin 5)
    (ij : i≠j) (hi : ¬Used r P (5*b+i.val)) (hj : ¬Used r P (5*b+j.val)) :
    blockDegree r P b≤3 := by
  classical
  have small : ∀(f : Fin 5 → Bool)(i j : Fin 5), i≠j → f i=false → f j=false →
      (∑k : Fin 5,(f k).toNat)≤3 := by decide
  let f := fun k : Fin 5=>decide (Used r P (5*b+k.val))
  have t := small f i j ij (by simp [f,hi]) (by simp [f,hj])
  unfold blockDegree
  exact (show (∑k : Fin 5, if Used r P (5*b+k.val) then 1 else 0)=∑k : Fin 5,(f k).toNat by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : Used r P (5*b+k.val) <;> simp [f,hk]) ▸ t

/-- The occupied matching ports are bounded in the outer pentagon and in
the pentagon containing the inner end of the unused matching edge. -/
theorem special_caps {r hh miss : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (hk : hh=0 ∨ hh=4) (p : Physical r hh miss P) :
    (¬Used r P 2 ∧ ¬Used r P 3) ∧ blockDegree r P 0≤3 ∧ blockDegree r P (step r 2 2/5)≤3 := by
  have param : r<11 := by simp at hr; omega
  have tab : ∀s : Fin 11, s.val∈[3,4,5,9] →
      step s.val 2 2≠1 ∧ step s.val 2 2≠3 ∧ step s.val 3 2≠2 ∧ step s.val 3 2≠4 ∧
      5*(step s.val 2 2/5)+2=step s.val 2 2 ∧ step s.val (step s.val 2 2) 2=2 := by decide +kernel
  obtain ⟨t21,t23,t32,t34,coord,inv⟩ := tab ⟨r,param⟩ hr
  have two : ¬Used r P 2 := by
    rintro (out|inn)
    · exact t23 (fol_out p.nodup out p.strip23)
    · exact t21 (fol_in p.nodup inn p.strip12)
  have three : ¬Used r P 3 := by
    rintro (out|inn)
    · exact t34 (fol_out p.nodup out p.strip34)
    · exact t32 (fol_in p.nodup inn p.strip23)
  refine ⟨⟨two,three⟩,degree_le_three r P 0 2 3 (by decide) two three,?_⟩
  let B:=step r 2 2/5
  have innerTwo : ¬Used r P (5*B+2) := by
    change ¬Used r P (5*(step r 2 2/5)+2)
    rw [coord]
    intro u
    rcases u with v|v
    · apply two; right
      change Follows P (step r 2 2) (step r (step r 2 2) 2) at v
      rwa [show step r (step r 2 2) 2=2 from inv] at v
    · apply two; left
      change Follows P (step r (step r 2 2) 2) (step r 2 2) at v
      rwa [show step r (step r 2 2) 2=2 from inv] at v
  have absent : ¬Used r P (5*B+hh) := by
    intro u
    have outside : hole r hh∉P := fun mem=>(p.span _ |>.mp mem).2 rfl
    rcases u with out|inn
    · exact outside (fol_mem out).2
    · exact outside (fol_mem inn).1
  rcases hk with rfl|rfl
  · exact degree_le_three r P B 2 0 (by decide) innerTwo absent
  · exact degree_le_three r P B 2 4 (by decide) innerTwo absent

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.degree_parity
#print axioms CubicTrap.HaarPentagon.DenseEleven.special_caps
