import InducedOctagon
import FirstContactQuotientDistance

namespace CubicTrap.HaarPentagon.FourDestinations
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange SharpRepair Alternating PentEscape
private def evenSlot (i : Fin 4) : Fin 8 := ⟨2*i.val,by omega⟩
private def oddSlot (i : Fin 4) : Fin 8 := ⟨2*i.val+1,by omega⟩

/-- Away from the two far-triangle primes, four sparse and four nonsparse
attained blocks form an induced alternating octagon with the shield at zero
whenever the shield is attained. -/
theorem eight_attained_octagon {p : ℕ} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (no11 : p≠11) (no31 : p≠31) {f a : Vertex p} {A : List (Vertex p)}
    (nd : A.Nodup) (law : EdgeChain (adj r) A) (long : 2≤A.length)
    (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A) (root : A.head?=some a) :
    let g := frame r
    let S := shieldBlocks g f A
    let sp := SparseTerminal g f A a
    (S ∩ {v | sp v}).ncard=4 → (S \ {v | sp v}).ncard=4 → g.block f∈S →
    ∃ b : Fin 8 → Block p, Function.Injective b ∧ b 0=g.block f ∧
      (∀j,b j∈S) ∧ (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
      (∀j,∀x∈S,g.quotientGraph.Adj (b j) x → x=b (j-1) ∨ x=b (j+1)) ∧ sp (b 1) ∧ sp (b 7) := by
  classical
  intro g S sp sc sd hit
  let C := S ∩ {v | sp v}
  let D := S \ {v | sp v}
  have nonsparse : ¬sp (g.block f) := by
    rintro ⟨_,_,_,off,_⟩
    exact off rfl
  obtain ⟨d,c,di,ci,base,dm,cm,pairs⟩ := sparse_destination_square r ord no11 no31 nd law long absent stuck root
    sc sd (g.block f) ⟨hit,nonsparse⟩
  have dis (j k : Fin 4) : d j≠c k := fun h=>(dm j).2 (h ▸ (cm k).2)
  let half (k : Fin 8) : Fin 4 := ⟨k.val/2,by omega⟩
  let b (k : Fin 8) := if k.val%2=0 then d (half k) else c (half k)
  have be (j) : b (evenSlot j)=d j := by
    change (if (2*j.val)%2=0 then d _ else c _)=d j
    rw [if_pos (by omega)]
    apply congrArg d
    apply Fin.ext
    change (2*j.val)/2=j.val
    omega
  have bo (j) : b (oddSlot j)=c j := by
    change (if (2*j.val+1)%2=0 then d _ else c _)=c j
    rw [if_neg (by omega)]
    apply congrArg c
    apply Fin.ext
    change (2*j.val+1)/2=j.val
    omega
  have covers : ∀k : Fin 8,(∃j,k=evenSlot j) ∨ (∃j,k=oddSlot j) := by decide
  have inj : Function.Injective b := by
    intro i j h
    rcases covers i with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases covers j with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [be,be] at h; exact congrArg evenSlot (di h)
    · rw [be,bo] at h; exact (dis _ _ h).elim
    · rw [bo,be] at h; exact (dis _ _ h.symm).elim
    · rw [bo,bo] at h; exact congrArg oddSlot (ci h)
  have belongs (k : Fin 8) : b k∈S := by
    rcases covers k with ⟨u,rfl⟩|⟨u,rfl⟩
    · rw [be]; exact (dm u).1
    · rw [bo]; exact (cm u).1
  have contact (j : Fin 4) {z} (mem : z∈({d j,d (j+1)} : Finset (Block p))) : g.quotientGraph.Adj (c j) z := by
    obtain ⟨u,v,_,_,_,pair⟩ := pairs j
    rw [pair] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨(c j,u),rfl,rfl⟩
    · exact ⟨(c j,v),rfl,rfl⟩
  have ring (j : Fin 8) : g.quotientGraph.Adj (b j) (b (j+1)) := by
    rcases covers j with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [(by decide : ∀x : Fin 4,evenSlot x+1=oddSlot x) k,be,bo]
      exact (contact k (by simp)).symm
    · rw [(by decide : ∀x : Fin 4,oddSlot x+1=evenSlot (x+1)) k,bo,be]
      exact contact k (by simp)
  have enum {Z : Set (Block p)} (size : Z.ncard=4) (t : Fin 4 → Block p)
      (ti : Function.Injective t) (inZ : ∀i,t i∈Z) : ∀x∈Z,∃i,t i=x := by
    let lift (i : Fin 4) : Z := ⟨t i,inZ i⟩
    have bij := (Fintype.bijective_iff_injective_and_card lift).mpr
      ⟨fun _ _ h=>ti (congrArg Subtype.val h),by rw [Fintype.card_fin,←Nat.card_eq_fintype_card]; exact size.symm⟩
    intro x hx
    obtain ⟨j,hj⟩ := bij.2 ⟨x,hx⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have floor : 6≤g.quotientGraph.girth := by simpa [g,no11] using contact_quotient_girth_floor r ord
  have chord := induced_octagon g.quotientGraph floor b inj ring
  have sp1 : sp (b 1) := by change sp (b (oddSlot 0)); rw [bo]; exact (cm 0).2
  have sp7 : sp (b 7) := by change sp (b (oddSlot 3)); rw [bo]; exact (cm 3).2
  refine ⟨b,inj,(be 0).trans base,belongs,ring,?_,sp1,sp7⟩
  intro j x xs ed
  have somewhere : ∃k,b k=x := by
    by_cases thin : sp x
    · obtain ⟨k,eqv⟩ := enum (Z:=C) sc c ci cm x ⟨xs,thin⟩
      exact ⟨oddSlot k,(bo k).trans eqv⟩
    · obtain ⟨k,eqv⟩ := enum (Z:=D) sd d di dm x ⟨xs,thin⟩
      exact ⟨evenSlot k,(be k).trans eqv⟩
  obtain ⟨k,rfl⟩ := somewhere
  exact (chord j k ed).symm.imp (congrArg b) (congrArg b)

end CubicTrap.HaarPentagon.FourDestinations
#print axioms CubicTrap.HaarPentagon.FourDestinations.eight_attained_octagon
