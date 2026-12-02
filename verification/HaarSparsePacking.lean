import TricyclicRoutes
import HaarSquareTurns
import SquareRouteDisagreement
import Mathlib.Data.Finset.Powerset

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.hop_has_two CubicTrap.PentagonFactor.hop_data
  CubicTrap.PentagonFactor.Hop CubicTrap.PentagonFactor.shield_lift_missing from SquareRouteDisagreement

open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- The two blocks reached by an unordered pair of nonconsecutive matching
ports of the given pentagon. -/
def FarDestinations (r : ZMod p) (b : Block p) (s : Finset (Block p)) : Prop :=
  ∃i j : Fin 5,i≠j ∧ i≠j+1 ∧ j≠i+1 ∧ s={cross r b i,cross r b j}

/-- An unordered pair of destinations determines at most one source at which
both ports are nonconsecutive. Two distinct sources would give a square with
far turns in opposite positions. -/
theorem far_pair_source_unique (r : ZMod p) (ord : orderOf r=5) {x y : Block p} {s}
    (one : FarDestinations r x s) (two : FarDestinations r y s) : x=y := by
  classical
  obtain ⟨i,j,ij,ifj,jfi,rfl⟩ := one
  obtain ⟨k,l,kl,kfl,lfk,eqv⟩ := two
  by_contra dif
  have inject (b : Block p) : Function.Injective (cross r b) := by
    intro a c same
    exact congrArg Prod.snd (simple_ports r ord (b,a) (b,c) rfl same)
  have align {k l : Fin 5} (kl : k≠l) (kf : k≠l+1) (lf : l≠k+1)
      (ak : cross r x i=cross r y k) (bl : cross r x j=cross r y l) : False := by
    let c : Fin 4 → Fin 5 := ![i,k,l,j]
    have ik : i≠k := by
      rintro rfl
      exact dif (by simpa [cross_invol] using congrArg (fun b=>cross r b i) ak)
    have lj : l≠j := by
      rintro rfl
      exact dif (by simpa [cross_invol] using congrArg (fun b=>cross r b l) bl)
    have nb (t : Fin 4) : c t≠c (t+1) := by
      fin_cases t <;> first | exact ik | exact kl | exact lj | exact ij.symm
    have close : cross r (cross r (cross r (cross r x (c 0)) (c 1)) (c 2)) (c 3)=x := by
      change cross r (cross r (cross r (cross r x i) k) l) j=x
      rw [ak,cross_invol,←bl,cross_invol]
    obtain ⟨t,_,_,ad,bd⟩ := square_turn_pair r ord x c nb close
    fin_cases t <;> simp [c] at ad bd <;> tauto
  have kIn : cross r y k∈({cross r x i,cross r x j}:Finset _) := eqv ▸ (by simp)
  have lIn : cross r y l∈({cross r x i,cross r x j}:Finset _) := eqv ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at kIn lIn
  rcases kIn with ki|kj <;> rcases lIn with li|lj
  · exact kl (inject y (ki.trans li.symm))
  · exact align kl kfl lfk ki.symm lj.symm
  · exact align kl.symm lfk kfl li.symm kj.symm
  · exact kl (inject y (kj.trans lj.symm))

/-- Assign each sparse attained block its distinct pair of nonsparse far-port destinations. -/
theorem sparse_pair_assignment (r : ZMod p) (ord : orderOf r=5) {f a : Vertex p} {A : List (Vertex p)}
    (nd : A.Nodup) (law : EdgeChain (adj r) A) (long : 2≤A.length)
    (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A) (root : A.head?=some a) :
    let S := shieldBlocks (frame r) f A
    let sparse := SparseTerminal (frame r) f A a
    let C := S ∩ {b | sparse b}
    let D := S \ {b | sparse b}
    ∃ f : C → Finset (Block p), Function.Injective f ∧
      ∀ b, f b ∈ D.toFinset.powersetCard 2 ∧ FarDestinations r b.val (f b) := by
  classical
  intro S sparse
  let C := S ∩ {b | sparse b}
  let D := S \ {b | sparse b}
  let F := D.toFinset
  have assign (b : C) : ∃ s∈F.powersetCard 2,FarDestinations r b.val s := by
    obtain ⟨Q,z,run,tip,loc⟩ := b.property.1
    obtain ⟨_,_,_,off,_⟩ := b.property.2
    have ss := b.property.2
    have no : (frame r).block z≠(frame r).block f := fun eqv=>off (loc.symm.trans eqv)
    obtain ⟨u,v,uv,⟨U,hu⟩,⟨V,hv⟩⟩ := CubicTrap.PentagonFactor.hop_has_two nd law long absent stuck run tip no
    obtain ⟨su,rU,x,lx,bx⟩ := CubicTrap.PentagonFactor.hop_data absent law run tip hu
    obtain ⟨sv,rV,y,ly,by'⟩ := CubicTrap.PentagonFactor.hop_data absent law run tip hv
    obtain ⟨P,qu,cu⟩ := hu
    obtain ⟨T,qv,cv⟩ := hv
    have ru := CubicTrap.PentagonFactor.shield_lift_missing (g:=frame r) (f:=f) absent (run.ordinary.trans qu.root)
    have rv := CubicTrap.PentagonFactor.shield_lift_missing (g:=frame r) (f:=f) absent (run.ordinary.trans qv.root)
    have bu := su.trans loc
    have bv := sv.trans loc
    have sU : SparseTerminal (frame r) f A a ((frame r).block u) := bu ▸ ss
    have sV : SparseTerminal (frame r) f A a ((frame r).block v) := bv ▸ ss
    have safe : ¬Uses A f (mate r f) := fun use=>absent (uses_mem_right use)
    have first : (frame r).block ((frame r).mate u)∈F := Set.mem_toFinset.mpr
      ⟨⟨U,x,rU,lx,bx⟩,fun sp=>sparse_cross_separated (frame r) nd law safe stuck root ru rU cu ⟨sU,sp⟩⟩
    have second : (frame r).block ((frame r).mate v)∈F := Set.mem_toFinset.mpr
      ⟨⟨V,y,rV,ly,by'⟩,fun sp=>sparse_cross_separated (frame r) nd law safe stuck root rv rV cv ⟨sV,sp⟩⟩
    have diff : (frame r).block ((frame r).mate u)≠(frame r).block ((frame r).mate v) :=
      fun eqv=>uv (simple_ports r ord _ _ (bu.trans bv.symm) eqv)
    obtain ⟨far₁,far₂⟩ := sparse_two_cross_far (frame r) nd law safe stuck root ru rv cu cv (bu.trans bv.symm) uv sU
    refine ⟨{(frame r).block ((frame r).mate u),(frame r).block ((frame r).mate v)},
      Finset.mem_powersetCard.mpr ⟨by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro first second,
        Finset.card_pair diff⟩,u.2,v.2,fun eqv=>uv (Prod.ext (bu.trans bv.symm) eqv),far₂,far₁,?_⟩
    change {cross r u.1 u.2,cross r v.1 v.2}={cross r b.val u.2,cross r b.val v.2}
    change u.1=b.val at bu
    change v.1=b.val at bv
    rw [bu,bv]
  choose s hs good using assign
  refine ⟨s, ?_, fun b => ⟨hs b, good b⟩⟩
  intro b c eqv
  exact Subtype.ext (far_pair_source_unique r ord (good b) (eqv.symm ▸ good c))

/-- At any cycle rank, the sparse attained blocks inject into unordered pairs
of distinct nonsparse attained blocks. -/
theorem sparse_pair_packing (r : ZMod p) (ord : orderOf r=5) {f a : Vertex p} {A : List (Vertex p)}
    (nd : A.Nodup) (law : EdgeChain (adj r) A) (long : 2≤A.length)
    (absent : mate r f∉A) (stuck : ¬UsableGrowth (frame r) f A) (root : A.head?=some a) :
    let S := shieldBlocks (frame r) f A
    let sparse := SparseTerminal (frame r) f A a
    (S ∩ {b | sparse b}).ncard ≤ (S \ {b | sparse b}).ncard.choose 2 := by
  classical
  intro S sparse
  let C := S ∩ {b | sparse b}
  let D := S \ {b | sparse b}
  let F := D.toFinset
  obtain ⟨s, injS, good⟩ := sparse_pair_assignment r ord nd law long absent stuck root
  let setMap (b : C) : F.powersetCard 2 := ⟨s b, (good b).1⟩
  have inj : Function.Injective setMap := fun _ _ h => injS (congrArg Subtype.val h)
  have cnt := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Finset.card_powersetCard,←Set.ncard_eq_toFinset_card'] at cnt
  simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card] using cnt

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.far_pair_source_unique
#print axioms CubicTrap.HaarPentagon.sparse_pair_packing
