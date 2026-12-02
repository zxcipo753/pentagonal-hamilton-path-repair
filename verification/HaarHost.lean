import HaarFamily
namespace CubicTrap.HaarPentagon
variable {p : ℕ}

def up (v : Vertex p) : Vertex p := (v.1,v.2+1)
def down (v : Vertex p) : Vertex p := (v.1,v.2-1)
theorem moves (r : ZMod p) (v w : Vertex p) : (graph r).Adj v w ↔
    w=mate r v ∨ w=up v ∨ w=down v := by
  rw [graph_adj]; rcases v with ⟨b,i⟩; rcases w with ⟨d,j⟩
  simp only [up,down,Prod.mk.injEq,← sub_eq_iff_eq_add,eq_comm (a:=b) (b:=d)]
  aesop
theorem cubic [NeZero p] (r : ZMod p) (v : Vertex p) : (graph r).degree v=3 := by
  classical
  have eqv : (graph r).neighborFinset v={mate r v,up v,down v} := by
    ext w; simp [moves]
  have m₁ : mate r v≠up v := fun h => cross_ne r v.1 v.2 (congrArg Prod.fst h)
  have m₂ : mate r v≠down v := fun h => cross_ne r v.1 v.2 (congrArg Prod.fst h)
  have ud : up v≠down v := fun h =>
    (show ∀ i : Fin 5,i+1≠i-1 by decide) _ (congrArg Prod.snd h)
  simp [SimpleGraph.degree,eqv,m₁,m₂,ud]

theorem port_add (r : ZMod p) (ord : orderOf r=5) (i j : Fin 5) :
    port r (i+j)=port r i*port r j := by
  unfold port
  rw [Fin.val_add,←pow_add]
  simpa only [ord] using pow_mod_orderOf r (i.val+j.val)

theorem size [NeZero p] : Fintype.card (Vertex p)=10*p := by
  simp only [Vertex,Block,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
  omega

private def affine (r : ZMod p) (s : Bool) (x : ZMod p) (j : Fin 5) (v : Vertex p) : Vertex p :=
  ((if s then !v.1.1 else v.1.1, x+if s then -(v.1.2*port r j) else v.1.2*port r j), v.2+j)

private theorem affine_inj [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (s x j) :
    Function.Injective (affine r s x j) := by
  have rne : r≠0 := fun eqv => (by decide : (1:Fin 5)≠2) (port_inj r ord (by simp [port,eqv]))
  have fac : port r j≠0 := pow_ne_zero _ rne
  rintro ⟨⟨b,z⟩,i⟩ ⟨⟨c,w⟩,k⟩ eqv
  cases s <;> simp [affine,fac] at eqv ⊢ <;> exact eqv

private theorem affine_mate (r : ZMod p) (ord : orderOf r=5) (s x j) (v : Vertex p) :
    affine r s x j (mate r v)=mate r (affine r s x j v) := by
  rcases v with ⟨⟨b,z⟩,i⟩
  cases s <;> cases b <;> simp [affine,mate,cross,port_add r ord] <;> ring

private noncomputable def affineIso [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (s : Bool) (x : ZMod p) (j : Fin 5) :
    graph r ≃g graph r where
  toEquiv := Equiv.ofBijective (affine r s x j) (Finite.injective_iff_bijective.mp (affine_inj r ord s x j))
  map_rel_iff' := by
    intro v w
    change (graph r).Adj (affine r s x j v) (affine r s x j w) ↔ (graph r).Adj v w
    rw [moves,moves,←affine_mate r ord]
    have au : affine r s x j (up v)=up (affine r s x j v) := by simp [affine,up,add_right_comm]
    have ad : affine r s x j (down v)=down (affine r s x j v) := by simp [affine,down,sub_eq_add_neg,add_right_comm]
    rw [←au,←ad]
    simp only [(affine_inj r ord s x j).eq_iff]

theorem vertex_transitive [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (u v : Vertex p) :
    ∃ f : graph r ≃g graph r, f u=v := by
  let o : Vertex p := ((false,0),0)
  have toPoint (w : Vertex p) : ∃ f : graph r ≃g graph r, f o=w := by
    rcases w with ⟨⟨s,x⟩,j⟩
    refine ⟨affineIso r ord s x j,?_⟩
    change affine r s x j o=_
    cases s <;> simp [affine,o]
  obtain ⟨a,ha⟩ := toPoint u
  obtain ⟨b,hb⟩ := toPoint v
  exact ⟨a.symm.trans b,by rw [←ha]; simpa using hb⟩

private theorem ringReach (r : ZMod p) (b : Block p) (i j : Fin 5) :
    (graph r).Reachable (b,i) (b,j) := by
  have it (n : ℕ) : (graph r).Reachable (b,i) (b,i+(n:Fin 5)) := by
    induction n with
    | zero => simpa using (SimpleGraph.Reachable.rfl : (graph r).Reachable (b,i) (b,i))
    | succ n ih =>
      exact ih.trans (((moves r _ _).mpr (.inr (.inl (by simp [up,add_assoc])))).reachable)
  simpa using it (j-i).val

private theorem blockReach (r : ZMod p) (b : Block p) (i : Fin 5) :
    (graph r).Reachable (b,0) (cross r b i,0) :=
  (ringReach r b 0 i).trans ((((moves r (b,i) _).mpr (.inl rfl)).reachable).trans
    (ringReach r (cross r b i) i 0))

theorem connected [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) : (graph r).Connected := by
  let d := port r 0-port r 1
  have nonzero : d≠0 := sub_ne_zero.mpr fun h =>
    (by decide : (0 : Fin 5)≠1) (port_inj r ord h)
  let o : Vertex p := ((false,0),0)
  have it (n : ℕ) : (graph r).Reachable o ((false,(n:ZMod p)*d),0) := by
    induction n with
    | zero => simpa [o] using (SimpleGraph.Reachable.rfl : (graph r).Reachable o o)
    | succ n ih =>
      have a := blockReach r (false,(n:ZMod p)*d) 0
      have b := blockReach r (cross r (false,(n:ZMod p)*d) 0) 1
      convert ih.trans (a.trans b) using 1
      simp [cross,Nat.cast_succ,add_mul,d]
      ring
  have left (x : ZMod p) : (graph r).Reachable o ((false,x),0) := by
    simpa [nonzero] using it (x/d).val
  have all (v : Vertex p) : (graph r).Reachable o v := by
    rcases v with ⟨⟨b,x⟩,i⟩
    cases b
    · exact (left x).trans (ringReach r _ _ _)
    · have m := (left (x-port r 0)).trans (blockReach r (false,x-port r 0) 0)
      exact (show (graph r).Reachable o ((true,x),0) by simpa [cross] using m).trans (ringReach r _ _ _)
  exact ⟨fun u v => (all u).symm.trans (all v)⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.vertex_transitive
#print axioms CubicTrap.HaarPentagon.connected
#print axioms CubicTrap.HaarPentagon.cubic
