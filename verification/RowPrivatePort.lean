import TailRows25
import MarkedExteriorColours

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ}

private theorem last_colour (a b c d x k : Fin 5) (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) (xa : x≠a) (xb : x≠b) (xc : x≠c) (xd : x≠d)
    (ka : k≠a) (kb : k≠b) (kc : k≠c) (kd : k≠d) : k=x := by
  by_contra dif
  have distinct : Function.Injective (![a,b,c,d,x,k] : Fin 6 → Fin 5) := by
    intro i j eqv
    fin_cases i <;> fin_cases j <;> simp_all
  have := Fintype.card_le_of_injective _ distinct
  simp at this

theorem row_private_port (r : ZMod p) (D : Rim (adj r) (mate r)) {L R : List (Vertex p)}
    {z : Vertex p} (M : TailRows r D L z) (pm : L.Perm R) (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (bi : Function.Injective b) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (off : ∀t i j,M.v t=b i → M.v (t+1)=b j → False)
    (full : ∀j k,(b j,k)∈L) (last : M.v 25=b 0)
    (n0 : ∀t j,M.v t=b j → t≠0)
    (miss : ∀j,j≠0 → ∃u : Vertex p,u.1=b j ∧ mate r u∉D.f 4::R)
    (t : Fin 26) (j : Fin 6) (atJ : M.v t=b j) (other : j≠0) (k : Fin 5)
    (ka : k≠M.d (t-1)) (kb : k≠M.d t) (kc : k≠c j) (kd : k≠c (j-1)) :
    mate r (b j,k)∉D.f 4::R := by
  let T := D.f 4::R
  have lower := n0 t j atJ
  have upper : t≠25 := fun eqv=>other (bi (atJ.symm.trans (eqv ▸ last)))
  have next0 : t+1≠0 := (by decide : ∀u : Fin 26,u≠25 → u+1≠0) t upper
  have inRow (i) {u : Vertex p} (hu : u∈M.Y i) : u∈T := by
    apply (pm.cons (D.f 4)).mem_iff.mp
    rw [←M.read]
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hu⟩
  have before : mate r (b j,M.d (t-1))∈T := by
    have crossBack := M.step (t-1)
    rw [sub_add_cancel,atJ] at crossBack
    have back : cross r (b j) (M.d (t-1))=M.v (t-1) := by rw [←crossBack,cross_invol]
    change (cross r (b j) _,_)∈T
    rw [back]
    exact inRow _ (List.mem_of_getLast? (M.lasts (t-1)))
  have after : mate r (b j,M.d t)∈T := by
    have fwd := M.step t
    rw [atJ] at fwd
    change (cross r (b j) _,_)∈T
    rw [fwd]
    have h := (M.ends (t+1) next0).1
    rw [add_sub_cancel_right] at h
    exact inRow _ (List.mem_of_mem_head? (Option.mem_def.mpr h))
  have right (i) : mate r (b i,c i)∈T := by
    change (cross r (b i) _,_)∈T
    rw [ring]
    exact List.mem_cons_of_mem _ (pm.mem_iff.mp (full _ _))
  have left (i) : mate r (b i,c (i-1))∈T := by
    have prev:=ring (i-1)
    rw [sub_add_cancel] at prev
    change (cross r (b i) _,_)∈T
    rw [←prev,cross_invol]
    exact List.mem_cons_of_mem _ (pm.mem_iff.mp (full _ _))
  have ecd : c j≠c (j-1) := by
    intro eqv
    have prev:=ring (j-1)
    rw [sub_add_cancel] at prev
    have h := ring j
    rw [eqv,←prev,cross_invol] at h
    exact (by decide : ∀i : Fin 6,i-1≠i+1) j (bi h)
  obtain ⟨ac,ad,bc,bd⟩ := exterior_excludes_ring_colours r b c ring M.v M.d M.step off atJ
  have sep := (M.order t lower (atJ ▸ full j)).1
  have ab : M.d (t-1)≠M.d t := by
    intro eqv
    rw [eqv] at sep
    exact (by decide : ∀u : Fin 5,u≠u+1) _ (sep.elim id id)
  obtain ⟨⟨u,x⟩,bx,no⟩ := miss j other
  change u=b j at bx
  subst u
  have nop (a) (live : mate r (b j,a)∈T) : x≠a := fun eqv=>no (eqv ▸ live)
  have eqv := last_colour _ _ _ _ x k ab ac ad bc bd ecd (nop _ before) (nop _ after)
    (nop _ (right j)) (nop _ (left j)) ka kb kc kd
  exact eqv ▸ no

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.row_private_port
