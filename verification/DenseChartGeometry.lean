import ElevenAdverseRepair
import PaletteDistance

namespace CubicTrap.HaarPentagon.DenseEleven
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor
open ElevenAtlas ElevenAtlasCoverage OriginalContact110
open private CubicTrap.PaletteDistance.internal CubicTrap.PaletteDistance.single from PaletteDistance
open private CubicTrap.HaarPentagon.vertex_code CubicTrap.HaarPentagon.label_code
  CubicTrap.HaarPentagon.label_properties CubicTrap.HaarPentagon.collect_pair
  CubicTrap.HaarPentagon.edge_of_pair from AdverseCoordinates11

/-- Every matching colour has twice its multiplicity plus its endpoint count at least 17. -/
def Dense (P : List (Vertex 11)) : Prop := ∀ c : Fin 5,
  17 ≤ 2*PaletteDistance.internalCount (fun x : Vertex 11 => decide (x.2=c)) P +
    PaletteDistance.tips (fun x : Vertex 11 => decide (x.2=c)) P

private theorem marks_map {α β : Type} (f : α→β) (p : α→Bool) (q : β→Bool) (ok : ∀x,q (f x)=p x) :
    ∀L : List α, PaletteDistance.internalCount q (L.map f) = PaletteDistance.internalCount p L
  | [] => by simp [PaletteDistance.internalCount,edges]
  | [_] => by simp [PaletteDistance.internalCount,edges]
  | x::y::L => by
    have ih := marks_map f p q ok (y::L)
    simp only [PaletteDistance.internalCount,List.map_cons,edges,Multiset.countP_add,CubicTrap.PaletteDistance.single] at ih ⊢
    change (q (f x) && q (f y)).toNat+_ = (p x && p y).toNat+_
    rw [ok,ok,ih]

private theorem tips_map {α β : Type} (f : α→β) (p : α→Bool) (q : β→Bool) (ok : ∀x,q (f x)=p x)
    (L : List α) : PaletteDistance.tips q (L.map f)=PaletteDistance.tips p L := by
  simp only [PaletteDistance.tips,List.head?_map,List.getLast?_map,Option.map_map]
  have eqv : ((fun x => (q x).toNat) ∘ f)=(fun x=>(p x).toNat) := by funext x; simp [ok,Function.comp_def]
  rw [eqv]

theorem local_floor (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (den : Dense P) (c : Fin 5) :
    let L := (P.map (localVertex r ord a v)).map lab
    let C := fun n : Nat => decide (n%5=c.val)
    17 ≤ 2*PaletteDistance.internalCount C L + PaletteDistance.tips C L := by
  intro L C
  obtain ⟨k,hk⟩ := (show ∀(i : Fin 5) (v : Bool) (c : Fin 5),∃k : Fin 5,∀b : Fin 5,
    (localColour i v b).val=c.val ↔ b=k from by decide +kernel) a.2 v c
  let F := lab ∘ localVertex r ord a v
  let S := fun x : Vertex 11=>decide (x.2=k)
  have ok (x : Vertex 11) : C (F x)=S x := by
    change decide (lab (localVertex r ord a v x)%5=c.val)=decide (x.2=k)
    rw [(CubicTrap.HaarPentagon.label_properties _).2]
    change decide ((localColour a.2 v x.2).val=c.val)=decide (x.2=k)
    simp only [hk x.2]
  have eqL : L=P.map F := by simp [L,F]
  rw [eqL]
  rw [marks_map F S C ok P,tips_map F S C ok P]
  exact den k

theorem uncoloured_physical (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (h : Vertex 11) (k : Fin 5) (nd : P.Nodup) (legal : EdgeChain (adj r) P)
    (span : ∀x,x∈P ↔ x≠h)
    (atHole : localVertex r ord a v h=atlasHole (localParameter r v) k.val) :
    let L := (P.map (localVertex r ord a v)).map lab
    L.head?=some 0 → (∃U y T,L=U++1::2::3::4::y::T) →
    Physical (localParameter r v).val k.val 5 L := by
  intro L hd strip
  let E := localVertex r ord a v
  let s := localParameter r v
  obtain ⟨nd',_,span',size⟩ := local_path_data r ord a v P h nd legal span
  have inj : Function.Injective lab := Function.LeftInverse.injective CubicTrap.HaarPentagon.vertex_code
  have labmem (n : Nat) : n∈L ↔ n<110 ∧ n≠lab (E h) := by
    constructor
    · intro mem
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      exact ⟨(CubicTrap.HaarPentagon.label_properties u).1,fun eqv=>(span' u).mp hu (inj eqv)⟩
    · rintro ⟨small,diff⟩
      have hn := CubicTrap.HaarPentagon.label_code small
      exact List.mem_map.mpr ⟨vtx n,(span' _).mpr (fun eqv=>diff (hn.symm.trans (congrArg lab eqv))),hn⟩
  obtain ⟨A,y,T,form⟩ := strip
  refine Physical.of_strip (nd'.map inj) hd (by simpa [L] using size) ?_ ?_ ?_ form
  · intro x
    rw [←chart_hole_code,←atHole]
    exact labmem x
  · intro x y pair
    change (x,y)∈L.zip L.tail at pair
    simp only [L,List.map_map] at pair
    obtain ⟨u,w,rfl,rfl,_,actual⟩ := CubicTrap.HaarPentagon.collect_pair pair
    exact chart_neighbours s (E u) (E w) ((local_adj r ord a u w v).trans (CubicTrap.HaarPentagon.edge_of_pair legal actual))
  · intro x no
    omega

end CubicTrap.HaarPentagon.DenseEleven
