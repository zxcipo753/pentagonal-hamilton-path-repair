import MaskSpec
open scoped Classical
namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ} {r : ZMod p} {P : List (Vertex p)} {h : Vertex p} {i : Fin 5}

def RimFault (P : List (Vertex p)) (i : Fin 5) (B : Block p) := Uses P (B,i) (B,i+1)

private theorem match_a {B} (m : MaskAt r P h B i) : m.a=true ↔ portUsed r P B i := by
  simpa [ext,atPort,portUsed] using m.ext_iff 0
private theorem match_b {B} (m : MaskAt r P h B i) : m.b=true ↔ portUsed r P B (i+1) := by
  simpa [ext,atPort,portUsed] using m.ext_iff 1
private theorem match_k {B} (m : MaskAt r P h B i) : m.k=true ↔ portUsed r P B (i+3) := by
  simpa [ext,atPort,portUsed] using m.ext_iff 3
private theorem fault_iff {B} (m : MaskAt r P h B i) : rim m.R 0=true ↔ RimFault P i B := by
  simpa [atPort,RimFault] using m.rim_iff 0

private theorem ordinary_local {B} (m : MaskAt r P h B i) (nh : B≠h.1)
    (ne : ∀ t, ¬IsEnd P (atPort B i t)) : portUsed r P B i ∧ portUsed r P B (i+1) ∧
      ¬portUsed r P B (i+3) ∧ ¬RimFault P i B := by
  have dg (t : Fin 5) : degree m.R m.a m.b m.k t=2 := by
    rw [m.degrees,if_neg (fun eqv => nh (congrArg Prod.fst eqv)),if_neg (ne t)]
  obtain ⟨a,b,k,f⟩ := ordinary _ _ _ _ dg m.gap
  exact ⟨(match_a m).mp a,(match_b m).mp b,fun u => Bool.noConfusion (k.symm.trans ((match_k m).mpr u)),
    fun u => Bool.noConfusion (f.symm.trans ((fault_iff m).mpr u))⟩

private theorem one_end_degrees {B} (m : MaskAt r P h B i) {z : Fin 5} (nh : B≠h.1)
    (ne : ∀ t, IsEnd P (atPort B i t) ↔ t=z) (t : Fin 5) :
    degree m.R m.a m.b m.k t=if t=z then 1 else 2 := by
  rw [m.degrees,if_neg (fun eqv => nh (congrArg Prod.fst eqv)),ne]
  by_cases eqv : t=z <;> simp [eqv]

private theorem at_hole (m : MaskAt r P h h.1 i) (endU : ¬IsEnd P (up h))
    (endD : ¬IsEnd P (down h)) :
    (h.2-i=2 ∨ h.2-i=4) ∧ portUsed r P h.1 (i+3) := by
  let t := h.2-i
  have id : atPort h.1 i t=h := by simp [atPort,t]
  have plus : atPort h.1 i (t+1)=up h := by simp [atPort,up,t,←add_assoc]
  have minus : atPort h.1 i (t-1)=down h := by
    exact congrArg (fun s : Fin 5 => (h.1,s)) (show i+(h.2-i-1)=h.2-1 by abel)
  have neqU : up h≠h := fun eqv => (show ∀ a : Fin 5, a+1≠a by decide) _ (congrArg Prod.snd eqv)
  have neqD : down h≠h := fun eqv => (show ∀ a : Fin 5, a-1≠a by decide) _ (congrArg Prod.snd eqv)
  have ⟨whereH,used⟩ := hole_forces m.R m.a m.b m.k t
    (by simp [m.degrees,id]) (by simp [m.degrees,minus,neqD,endD]) (by simp [m.degrees,plus,neqU,endU])
  exact ⟨whereH,(match_k m).mp used⟩

private theorem opposite_end {B} (m : MaskAt r P h B i) (nh : B≠h.1) (used : portUsed r P B (i+3)) :
    ∃ z : Fin 5, (z=2 ∨ z=4) ∧ IsEnd P (atPort B i z) := by
  have k := (match_k m).mpr used
  have lim := m.degrees 3
  have limited : degree m.R m.a m.b true 3≤2 := by
    rw [←k,lim]
    split_ifs <;> omega
  have post (t : Fin 5) (low : degree m.R m.a m.b true t<2) : IsEnd P (atPort B i t) := by
    apply Classical.byContradiction
    intro nt
    rw [←k,m.degrees,if_neg (fun eqv => nh (congrArg Prod.fst eqv)),if_neg nt] at low
    exact (Nat.lt_irrefl _ low)
  rcases low_neighbour m.R m.a m.b limited with l|l
  · exact ⟨2,.inl rfl,post _ l⟩
  · exact ⟨4,.inr rfl,post _ l⟩

/-- Distribution of extra rim and matching edges. The last clause provides the
two possible oriented long arcs in the third exceptional pentagon. -/
structure Layout (r : ZMod p) (P : List (Vertex p)) (h : Vertex p) (i : Fin 5) where
  B : Block p
  D : Block p
  across : cross r h.1 (i+3)=B
  onlyK : ∀ X, portUsed r P X (i+3) → X=h.1 ∨ X=B
  faults : ∀ X, RimFault P i X → X=h.1 ∨ X=D
  finalArc : D≠h.1 → RimFault P i D →
    (IsEnd P (atPort D i 4) ∧ ∀t : Fin 5, t≠4 → Uses P (atPort D i t) (atPort D i (t+1))) ∨
    (IsEnd P (atPort D i 2) ∧ ∀t : Fin 5, t≠1 → Uses P (atPort D i t) (atPort D i (t+1)))


private theorem offset_iff (v : Vertex p) (t : Fin 5) :
    atPort v.1 i t=v ↔ t=v.2-i := by
  obtain ⟨B,v⟩ := v
  simp [atPort,eq_sub_iff_add_eq,add_comm]

private theorem port_eq (B : Block p) (x y : Fin 5) : atPort B i x=atPort B i y ↔ x=y := by
  simp [atPort]

theorem layout_of_masks (ord : orderOf r=5) (M : ∀ B, MaskAt r P h B i) {u v : Vertex p}
    (tips : ∀x,IsEnd P x ↔ x=u ∨ x=v) (endU : ¬IsEnd P (up h)) (endD : ¬IsEnd P (down h)) :
    Nonempty (Layout r P h i) := by
  let B := cross r h.1 (i+3)
  have ba : B≠h.1 := cross_ne r h.1 _
  have ⟨hCol,kA⟩ := at_hole (M h.1) endU endD
  have kB : portUsed r P B (i+3) := (used_across ..).mp kA
  obtain ⟨z,zCol,zTip⟩ := opposite_end (M B) ba kB
  obtain ⟨y,endpoints⟩ : ∃y : Vertex p, ∀x,IsEnd P x ↔ x=atPort B i z ∨ x=y := by
    rcases (tips _).mp zTip with eqv|eqv
    · exact ⟨v,fun x => by rw [eqv,tips]⟩
    · exact ⟨u,fun x => by rw [eqv,tips,or_comm]⟩
  have reg (X : Block p) (xa : X≠h.1) (xb : X≠B) (xd : X≠y.1) :=
    ordinary_local (M X) xa (fun t endX => ((endpoints _).mp endX).elim
      (fun eqv => xb (congrArg Prod.fst eqv)) (fun eqv => xd (congrArg Prod.fst eqv)))
  have regular (X) (xa : X≠h.1) (xb : X≠B) (xd : X≠y.1) :=
    And.intro (reg X xa xb xd).1 (reg X xa xb xd).2.1
  have onlyK := unique_isolated_edge (P:=P) (r:=r) (A:=h.1) (B:=B) (D:=y.1) (k:=i+3) rfl
    (fun X u => by
      by_cases a : X=h.1
      · exact .inl a
      by_cases b : X=B
      · exact .inr (.inl b)
      by_cases d : X=y.1
      · exact .inr (.inr d)
      exact ((reg X a b d).2.2.1 u).elim)
  have ik : i≠i+3 := (show ∀i : Fin 5,i≠i+3 by decide) i
  have jk : i+1≠i+3 := (show ∀i : Fin 5,i+1≠i+3 by decide) i
  have ij : i≠i+1 := (show ∀i : Fin 5,i≠i+1 by decide) i
  have db : y.1≠B := by
    intro same
    obtain ⟨ai,aj⟩ := hole_has_both ord (A:=h.1) (B:=B) rfl ik jk
      (fun X xa xb => regular X xa xb (fun eqv => xb (eqv.trans same)))
    have noe (t : Fin 5) : ¬IsEnd P (atPort h.1 i t) := fun u => ((endpoints _).mp u).elim
      (fun eqv => ba (congrArg Prod.fst eqv).symm)
      (fun eqv => ba ((congrArg Prod.fst eqv).trans same).symm)
    have km := (match_k (M h.1)).mpr kA
    have deg (t : Fin 5) : degree (M h.1).R (M h.1).a (M h.1).b true t=
        if t=h.2-i then 0 else 2 := by
      rw [←km,(M h.1).degrees]
      by_cases eqv : t=h.2-i
      · simp [eqv,atPort]
      · simp [(offset_iff h t).not.mpr eqv,eqv,noe]
    exact hole_no_endpoint _ _ _ _ hCol deg (((match_a (M h.1)).mpr ai).trans ((match_b (M h.1)).mpr aj).symm)
  have bdeg := one_end_degrees (M B) ba (z:=z) (fun t => by
    rw [endpoints,port_eq]
    exact or_iff_left (fun eqv => db (congrArg Prod.fst eqv).symm))
  have bm := (match_k (M B)).mpr kB
  have ⟨beq,brim⟩ := opposite (M B).R (M B).a (M B).b z zCol (fun t => bm ▸ bdeg t)
  have good := opposite_has_colour (r:=r) (P:=P) (A:=h.1) (B:=B) (D:=y.1) ord rfl ik jk ij regular
  have bok := good.elim ((match_a (M B)).mpr) (fun d => beq.trans ((match_b (M B)).mpr d))
  have noB : ¬RimFault P i B := fun f => Bool.noConfusion ((brim bok).symm.trans ((fault_iff (M B)).mpr f))
  refine ⟨⟨B,y.1,rfl,onlyK,?_,?_⟩⟩
  · intro X fault
    by_cases a : X=h.1
    · exact .inl a
    by_cases d : X=y.1
    · exact .inr d
    by_cases b : X=B
    · exact (noB (b ▸ fault)).elim
    exact ((reg X a b d).2.2.2 fault).elim
  · intro da fault
    have dk : (M y.1).k=false := by
      cases eqv : (M y.1).k
      · rfl
      exact ((onlyK y.1 ((match_k (M y.1)).mp eqv)).elim da db).elim
    have dg := one_end_degrees (M y.1) da (z:=y.2-i) (fun t => by
      rw [endpoints,offset_iff]
      exact or_iff_right (fun eqv => db (congrArg Prod.fst eqv)))
    have yt : IsEnd P y := (endpoints y).mpr (.inr rfl)
    have rel (t : Fin 5) (eqv : y.2-i=t) : IsEnd P (atPort y.1 i t) :=
      (offset_iff y t).mpr eqv.symm ▸ yt
    rcases endpoint_arc (M y.1).R (M y.1).a (M y.1).b (y.2-i) (fun t => dk ▸ dg t) ((fault_iff (M y.1)).mpr fault) with
      ⟨e,f3,f2,f1,f0⟩|⟨e,f2,f3,f4,f0⟩
    · refine .inl ⟨rel _ e,fun t ne => ((M y.1).rim_iff t).mp ?_⟩
      fin_cases t <;> first | exact f0 | exact f1 | exact f2 | exact f3 | exact (ne rfl).elim
    · refine .inr ⟨rel _ e,fun t ne => ((M y.1).rim_iff t).mp ?_⟩
      fin_cases t <;> first | exact f0 | exact f2 | exact f3 | exact f4 | exact (ne rfl).elim

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.layout_of_masks
