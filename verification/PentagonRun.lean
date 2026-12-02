import BlockInterval

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open scoped Classical
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal

private theorem split_interval {α : Type} (q : α → Bool) (Q : List α)
    (intv : ¬[true,false,true].Sublist (Q.map q)) :
    ∃ L M R, Q=L++M++R ∧ (∀x∈L,q x=false) ∧ (∀x∈M,q x=true) ∧ (∀x∈R,q x=false) := by
  induction Q with
  | nil => exact ⟨[],[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨L,M,R,form,out,inside,tail⟩ := ih (fun sub => intv (sub.cons (q x)))
    cases hx : q x
    · refine ⟨x::L,M,R,by simp [form],?_,inside,tail⟩
      intro y hy
      exact (List.mem_cons.mp hy).elim (fun same=>same ▸ hx) (out y)
    · by_cases lnil : L=[]
      · exact ⟨[],x::M,R,by simp [form,lnil],by simp,
          (fun y hy=>(List.mem_cons.mp hy).elim (fun same=>same ▸ hx) (inside y)),tail⟩
      · have empt : M=[] := by
          by_contra non
          obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ lnil
          obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ non
          have l : [false].Sublist (L.map q) := List.singleton_sublist.mpr (List.mem_map.mpr ⟨a,ha,out _ ha⟩)
          have m : [true].Sublist (M.map q) := List.singleton_sublist.mpr (List.mem_map.mpr ⟨b,hb,inside _ hb⟩)
          have both := (l.append m).trans (List.sublist_append_left _ (R.map q))
          apply intv
          simp only [List.map_cons,hx,form,List.map_append]
          exact both.cons₂ true
        subst M
        exact ⟨[],[x],L++R,by simp [form],by simp,by simpa using hx,
          fun y hy=>(List.mem_append.mp hy).elim (out y) (tail y)⟩

private theorem list_word {V : Type} {M : List V} (len : M.length=5) :
    ∃ a b c d e, M=[a,b,c,d,e] := by
  rcases M with _|⟨a,M⟩ <;> simp at len
  rcases M with _|⟨b,M⟩ <;> simp at len
  rcases M with _|⟨c,M⟩ <;> simp at len
  rcases M with _|⟨d,M⟩ <;> simp at len
  rcases M with _|⟨e,M⟩ <;> simp at len
  exact ⟨a,b,c,d,e,by rw [len]⟩

private def near (a b : Fin 5) : Prop := b=a-1 ∨ b=a+1
private instance (a b : Fin 5) : Decidable (near a b) := inferInstanceAs (Decidable (_∨_))
set_option maxRecDepth 12000 in
private theorem full_ring : ∀a b c d e : Fin 5, [a,b,c,d,e].Nodup →
    near a b → near b c → near c d → near d e →
    ([a,b,c,d,e]=[a,a+1,a+2,a+3,a+4] ∨ [a,b,c,d,e]=[a,a-1,a-2,a-3,a-4]) := by decide +kernel

variable {α ι : Type} {e : α → α → Bool}

/-- In a full pentagon occurring in a single interval of a simple legal
order, the five consecutive ports appear clockwise or counterclockwise. -/
theorem single_interval_full_rim [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (B : Rim e g.mate) (Q : List α) (nd : Q.Nodup) (leg : EdgeChain e Q)
    (full : ∀i,B.f i∈Q) (one : SingleBlockInterval g (g.block (B.f 0)) Q) :
    ∃ L R j, Q=L++([j,j+1,j+2,j+3,j+4].map B.f)++R ∨
      Q=L++([j,j-1,j-2,j-3,j-4].map B.f)++R := by
  classical
  obtain ⟨L,M,R,form,out,inside,tail⟩ := split_interval _ Q one
  have on (x) (hx : x∈M) : g.block x=g.block (B.f 0) := of_decide_eq_true (inside x hx)
  have prev (i) : B.f i∉L := fun h=>by
    have := out _ h
    simp [CubicTrap.PentagonFactor.rim_blocks g B i] at this
  have after (i) : B.f i∉R := fun h=>by
    have := tail _ h
    simp [CubicTrap.PentagonFactor.rim_blocks g B i] at this
  have present (i) : B.f i∈M := by
    have hi := full i
    simpa [form,prev i,after i] using hi
  let F := Finset.univ.image (fun i : Fin 5 => B.f i)
  have image : M.toFinset=F := by
    ext x
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (on _ (List.mem_toFinset.mp h))
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (present j)
  have nm := (List.nodup_append.mp (List.nodup_append.mp (form ▸ nd)).1).2.1
  have law := (List.chain'_append.mp (List.chain'_append.mp (form ▸ leg)).1).2.1
  have count := congrArg Finset.card image
  rw [List.toFinset_card_of_nodup nm,Finset.card_image_of_injective _ B.f.injective] at count
  have len : M.length=5 := count
  obtain ⟨a,b,c,d,t,word⟩ := list_word len
  obtain ⟨i,ia⟩ := CubicTrap.PentagonFactor.rim_surject g B (on a (by simp [word]))
  obtain ⟨j,jb⟩ := CubicTrap.PentagonFactor.rim_surject g B (on b (by simp [word]))
  obtain ⟨k,kc⟩ := CubicTrap.PentagonFactor.rim_surject g B (on c (by simp [word]))
  obtain ⟨l,ld⟩ := CubicTrap.PentagonFactor.rim_surject g B (on d (by simp [word]))
  obtain ⟨m,mt⟩ := CubicTrap.PentagonFactor.rim_surject g B (on t (by simp [word]))
  subst a b c d t
  have deco : M=[i,j,k,l,m].map B.f := word
  have unique : [i,j,k,l,m].Nodup := List.Nodup.of_map B.f (deco ▸ nm)
  have nearOf (u v : Fin 5) (edge : e (B.f u) (B.f v)=true) : near u v := by
    rcases (B.adj u _).mp edge with h|h|h
    · exact Or.inl (B.f.injective h)
    · exact Or.inr (B.f.injective h)
    · exact (B.external u v h.symm).elim
  rw [word] at law
  have steps : near i j ∧ near j k ∧ near k l ∧ near l m := by
    simp [List.chain'_cons'] at law
    exact ⟨nearOf _ _ law.1,nearOf _ _ law.2.1,nearOf _ _ law.2.2.1,nearOf _ _ law.2.2.2⟩
  refine ⟨L,R,i,?_⟩
  rcases full_ring i j k l m unique steps.1 steps.2.1 steps.2.2.1 steps.2.2.2 with cw|ccw
  · exact Or.inl (by rw [form,deco,cw])
  · exact Or.inr (by rw [form,deco,ccw])

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.single_interval_full_rim
