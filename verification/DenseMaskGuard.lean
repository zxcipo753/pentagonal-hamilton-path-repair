import DenseMaskModel

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

private theorem coordinate_facts {r x : Nat} (hr : r∈[3,4,5,9]) (hx : x<55) :
    55≤step r x 2 ∧ step r x 2<110 ∧ step r (step r x 2) 2=x := by
  have facts : ∀r∈[3,4,5,9], ∀i : Fin 55,
      55≤step r i.val 2 ∧ step r i.val 2<110 ∧ step r (step r i.val 2) 2=i.val := by decide +kernel
  exact facts r hr ⟨x,hx⟩

private theorem colour_guard {r e x : Nat} {A P : List Nat} (hits : Hits r e P)
    (nb : A.Nodup) (bounds : ∀y∈A,y<55) (old : ∀y∈A,¬Used r P y)
    (hx : x<55) (nx : x∉A) (no : ¬Used r P x) :
    A.countP (fun y=>y%5==x%5)<(if x%5=0 ∨ x%5=e then 3 else 2) := by
  let c:=x%5
  let same := fun y : Nat=>y%5==c
  let L := (x::A).filter same
  let K := L.map fun y=>y/5
  let n : Nat:=if c=0 ∨ c=e then 4 else 3
  have inL {y} (hy : y∈L) : y<55 ∧ y%5=c ∧ ¬Used r P y := by
    obtain ⟨i,j⟩:=List.mem_filter.mp hy
    have eqv : y%5=c := eq_of_beq j
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨hx,eqv,no⟩
    · exact ⟨bounds _ i,eqv,old _ i⟩
  have nd : L.Nodup := (List.nodup_cons.mpr ⟨nx,nb⟩).filter _
  have ndK : K.Nodup := by
    apply nd.map_on
    intro u hu v hv eqv
    change u/5=v/5 at eqv
    have a:=(inL hu).2.1
    have b:=(inL hv).2.1
    omega
  have lift {j : Nat} (hj : j∈K) : j<11 ∧ ¬Used r P (5*j+c) := by
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hj
    have d:=inL hy
    change y/5<11 ∧ ¬Used r P (5*(y/5)+c)
    have eqv : 5*(y/5)+c=y := by omega
    exact ⟨by omega,by rw [eqv]; exact d.2.2⟩
  have kb : K.length<n := by
    apply Nat.lt_of_not_ge
    intro big
    obtain ⟨j,hj,use⟩:=hits c (Nat.mod_lt _ (by decide)) (K.take n)
      (ndK.sublist (List.take_sublist ..)) (fun j hj=>(lift (List.mem_of_mem_take hj)).1)
      (by rw [List.length_take,Nat.min_eq_left big])
    exact (lift (List.mem_of_mem_take hj)).2 use
  have size : K.length=A.countP same+1 := by
    simp [K,L,List.countP_eq_length_filter,same,c]
  change A.countP same<(if c=0 ∨ c=e then 3 else 2)
  by_cases spec : c=0 ∨ c=e
  · simp [n,spec] at kb ⊢; omega
  · simp [n,spec] at kb ⊢; omega

/-- A new absent port respects the right-block and colour multiplicity bounds. -/
theorem nextOK_of_absent {r e x : Nat} {A P : List Nat}
    (hr : r∈[3,4,5,9]) (hits : Hits r e P) (sat : Saturated r P)
    (nb : A.Nodup) (bounds : ∀y∈A,y<55) (old : ∀y∈A,¬Used r P y)
    (hx : x<55) (nx : x∉A) (no : ¬Used r P x) : nextOK r e A x=true := by
  have cnt := colour_guard hits nb bounds old hx nx no
  simp only [nextOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
  refine ⟨?_,cnt⟩
  by_cases sh : step r x 2 /5=step r 2 2/5
  · exact .inl sh
  right
  intro y hy eqb
  let X:=step r x 2
  let Y:=step r y 2
  have yb:=bounds y hy
  obtain ⟨xb,xx,invx⟩:=coordinate_facts hr hx
  obtain ⟨yb',yy,invy⟩:=coordinate_facts hr yb
  change Y/5=X/5 at eqb
  have distinct : Y%5≠X%5 := by
    intro cols
    have eqv : Y=X := by omega
    have yx : y=x := invy.symm.trans ((congrArg (fun z=>step r z 2) eqv).trans invx)
    exact nx (yx ▸ hy)
  have u:=sat.2 (X/5) (by dsimp [X]; omega) (by dsimp [X]; omega) sh
    (Y%5) (X%5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) distinct
  have ey : 5*(X/5)+Y%5=Y := by omega
  have ex : 5*(X/5)+X%5=X := by omega
  rw [ey,ex] at u
  rcases u with uy|ux
  · change Follows P Y (step r Y 2) ∨ Follows P (step r Y 2) Y at uy
    rw [show step r Y 2=y from invy] at uy
    exact old y hy uy.symm
  · change Follows P X (step r X 2) ∨ Follows P (step r X 2) X at ux
    rw [show step r X 2=x from invx] at ux
    exact no ux.symm
end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.nextOK_of_absent
