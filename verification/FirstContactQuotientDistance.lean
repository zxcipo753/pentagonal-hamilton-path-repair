import FirstContactObstruction
import HaarSquarePrime
import HaarGirth
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.CrossedContacts.neighbour_spacing
  CubicTrap.PentagonFactor.CrossedContacts.pivot_excludes_tip from FirstContactObstruction
variable {α ι : Type} {e : α → α → Bool}

private theorem detour (H : SimpleGraph ι) {a b : ι} (ab : H.Adj a b)
    (w : (H.deleteEdges {s(a,b)}).Walk b a) : H.girth ≤ w.length+1 := by
  classical
  let T := H.deleteEdges {s(a,b)}
  let le := H.deleteEdges_le {s(a,b)}
  let p := w.bypass.mapLe le
  have pat : p.IsPath := w.bypass_isPath.mapLe le
  have no : s(a,b)∉p.edges := by
    have no' : s(a,b)∉w.bypass.edges := fun h =>
      (SimpleGraph.deleteEdges_adj.mp (w.bypass.adj_of_mem_edges h)).2 (by simp)
    simpa [p,SimpleGraph.Walk.mapLe,SimpleGraph.Walk.edges_map] using no'
  have ring := (SimpleGraph.Walk.cons_isCycle_iff p ab).mpr ⟨pat,no⟩
  have low := SimpleGraph.le_egirth.mp (le_refl H.egirth) _ _ ring
  have num := ENat.toNat_le_toNat low (ENat.coe_ne_top _)
  rw [ENat.toNat_coe] at num
  have lelen := w.length_bypass_le
  simp [SimpleGraph.girth,p,SimpleGraph.Walk.mapLe] at num ⊢
  omega

private abbrev cutAt (g : Frame α ι e) (d : α) :=
  g.quotientGraph.deleteEdges {s(g.block d,g.block (g.mate d))}

private theorem project_edge (g : Frame α ι e) (simple : g.simplePorts) (d : α)
    {x y : α} (dx : x≠d) (dy : y≠d) (edge : e x y=true) :
    g.block x=g.block y ∨ (cutAt g d).Adj (g.block x) (g.block y) := by
  rcases (g.adj ..).mp edge with eqv|⟨same,_⟩
  · subst y
    right
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨⟨x,rfl,rfl⟩,?_⟩
    simp only [Set.mem_singleton_iff]
    intro duplicate
    rcases Sym2.eq_iff.mp duplicate with ⟨aa,bb⟩|⟨aa,bb⟩
    · exact dx (simple x d aa bb)
    · exact dy (simple (g.mate x) d bb (by rw [g.invol]; exact aa))
  · exact .inl same

private theorem project_two (g : Frame α ι e) (simple : g.simplePorts) (d : α)
    {x y z : α} (dx : x≠d) (dy : y≠d) (dz : z≠d) (xy : e x y=true) (yz : e y z=true) :
    g.block x=g.block z ∨ (cutAt g d).Adj (g.block x) (g.block z) := by
  by_cases a : g.block x=g.block y
  · rw [a]; exact project_edge g simple d dy dz yz
  by_cases b : g.block y=g.block z
  · rw [←b]; exact project_edge g simple d dx dy xy
  have one := ((g.adj ..).mp xy).resolve_right (fun h=>a h.1)
  have two := ((g.adj ..).mp yz).resolve_right (fun h=>b h.1)
  exact .inl (congrArg g.block ((g.invol x).symm.trans ((congrArg g.mate one.symm).trans two.symm)))

private theorem project_avoiding (g : Frame α ι e) (simple : g.simplePorts) (d : α)
    (v : ℕ → α) (L : ℕ) (start : v 0=g.mate d) (safe : ∀i≤L,v i≠d)
    (step : ∀i,i<L → e (v i) (v (i+1))=true) :
    ∃w : (cutAt g d).Walk (g.block (v 0)) (g.block (v L)), 2*w.length ≤ L := by
  induction L using Nat.twoStepInduction with
  | zero => exact ⟨.nil,by simp⟩
  | one =>
    have ed := step 0 (by decide)
    have same := ((g.adj ..).mp ed).resolve_left (by
      intro h; exact safe 1 (by decide) (h.trans ((congrArg g.mate start).trans (g.invol d))))
    have eqv : g.block (v 0)=g.block (v 1) := same.1
    rw [←eqv]
    exact ⟨.nil,by simp⟩
  | more L ih _ =>
    obtain ⟨w,low⟩ := ih (fun i le=>safe i (by omega)) (fun i lt=>step i (by omega))
    have next := project_two g simple d (safe L (by omega)) (safe (L+1) (by omega))
      (safe (L+2) (by omega)) (step L (by omega)) (step (L+1) (by omega))
    rcases next with eqv|edge
    · rw [←eqv]; exact ⟨w,by omega⟩
    · exact ⟨w.concat edge,by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- Avoiding the deleted vertex, its mate is at distance at least twice
the quotient girth minus two from each of its rim neighbours. -/
theorem mate_detour (g : Frame α ι e) (simple : g.simplePorts) (d : α)
    (v : ℕ → α) (L : ℕ) (start : v 0=g.mate d) (finish : g.block (v L)=g.block d)
    (safe : ∀i≤L,v i≠d) (step : ∀i,i<L → e (v i) (v (i+1))=true) :
    2*(g.quotientGraph.girth-1)≤L := by
  obtain ⟨w,low⟩ := project_avoiding g simple d v L start safe step
  have back := detour g.quotientGraph (a:=g.block d) (b:=g.block (g.mate d)) ⟨d,rfl,rfl⟩
    (w.copy (congrArg g.block start) finish)
  rw [SimpleGraph.Walk.length_copy] at back
  omega

private theorem indexed_detour (g : Frame α ι e) (simple : g.simplePorts)
    (v : ℕ → α) {i j n : ℕ} (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → e (v r) (v (r+1))=true) (hi : i<n) (hj : j<n)
    (mate : v i=g.mate (v n)) (rim : g.block (v j)=g.block (v n)) :
    i+2*(g.quotientGraph.girth-1)≤j ∨ j+2*(g.quotientGraph.girth-1) ≤ i := by
  have avoid (r) (rn : r<n) : v r≠v n := fun h=>rn.ne (inj (by omega) (by omega) h)
  by_cases le : i≤j
  · let a (r : ℕ) := v (i+r)
    have endp : a (j-i)=v j := by simp [a,show i+(j-i)=j by omega]
    have len := mate_detour g simple (v n) a (j-i) (by simpa [a] using mate)
      ((congrArg g.block endp).trans rim) (fun r rle=>avoid _ (by omega))
      (fun r lt=>step (i+r) (by omega))
    exact .inl (by omega)
  · let a (r : ℕ) := v (i-r)
    have endp : a (i-j)=v j := by simp [a,show i-(i-j)=j by omega]
    have len := mate_detour g simple (v n) a (i-j) (by simpa [a] using mate)
      ((congrArg g.block endp).trans rim) (fun r _=>avoid _ (by omega)) (by
        intro r lt
        have ed := g.symm _ _ (step (i-(r+1)) (by omega))
        simpa [a,show i-(r+1)+1=i-r by omega] using ed)
    exact .inr (by omega)

/-- The location of a single actual chord forces its protected return chord
throughout a suffix of 2 times the quotient girth plus 2. -/
theorem quotient_suffix_forces_return [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y) (large : 5≤G.egirth)
    (qg : 3≤g.quotientGraph.girth) (v : ℕ → α) {n k : ℕ} {f h : α}
    (inj : ∀{r s},r≤n → s≤n → v r=v s → r=s)
    (step : ∀r,r<n → e (v r) (v (r+1))=true)
    (span : ∀x,x≠h → ∃i≤n,v i=x) (far : e (v n) h≠true)
    (cut : 1<k) (kn : k<n) (short : n≤k+2*g.quotientGraph.girth+2)
    (unmarked₁ : v n≠f) (unmarked₂ : v n≠g.mate f)
    (contact : withoutEdge e f (g.mate f) (v 0) (v k)=true) :
    ∃i<k,withoutEdge e f (g.mate f) (v n) (v i)=true := by
  classical
  by_contra! miss
  let C:=frameRim g (v n)
  have cen : C.f 0=v n := by simp [C,frameRim,CubicTrap.PentEscape.listing]
  have bl (q : Fin 5) : g.block (C.f q)=g.block (v n) := by simp [C,frameRim,CubicTrap.PentEscape.listing,Frame.block]
  have ea : e (v n) (C.f 1)=true := cen ▸ (C.adj 0 _).mpr (.inr (.inl rfl))
  have eb : e (v n) (C.f 4)=true := cen ▸ (C.adj 0 _).mpr (.inl rfl)
  have em : e (v n) (g.mate (v n))=true := (g.adj ..).mpr (.inl rfl)
  have position (x : α) (ed : e (v n) x=true) :
      ∃t,k≤t ∧ t<n ∧ v t=x := by
    obtain ⟨s,hn,hx⟩ := span x (fun eqv=>far (eqv ▸ ed))
    have ne : s≠n := fun eqv => ((rep ..).mp ed).ne (eqv ▸ hx)
    have clear : withoutEdge e f (g.mate f) (v n) (v s)=true := by
      simp only [withoutEdge,hx,ed,Bool.true_and,decide_eq_true_eq]
      exact fun eqv=>(Sym2.eq_iff.mp eqv).elim (fun a=>unmarked₂ a.2) (fun b=>unmarked₁ b.2)
    exact ⟨s,by by_contra! lt; exact miss s lt clear,lt_of_le_of_ne hn ne,hx⟩
  obtain ⟨m,lm,hm,vm⟩ := position _ em
  obtain ⟨a,la,ha,va⟩ := position _ ea
  obtain ⟨b,lb,hb,vb⟩ := position _ eb
  have da := indexed_detour g simple v inj step hm ha vm ((congrArg g.block va).trans (bl 1))
  have db := indexed_detour g simple v inj step hm hb vm ((congrArg g.block vb).trans (bl 4))
  have ne : a≠b := fun eqv=>(by decide : (1:Fin 5)≠4)
    (C.f.injective (va.symm.trans ((congrArg v eqv).trans vb)))
  have rab : a+3≤b ∨ b+3≤a := by
    rcases lt_trichotomy a b with lt|eqv|gt
    · exact .inl (CubicTrap.PentagonFactor.CrossedContacts.neighbour_spacing G large inj (fun r hr=>(rep ..).mp (step r hr)) lt hb
        ((rep ..).mp (va ▸ ea)) ((rep ..).mp (vb ▸ eb)))
    · contradiction
    · exact .inr (CubicTrap.PentagonFactor.CrossedContacts.neighbour_spacing G large inj (fun r hr=>(rep ..).mp (step r hr)) gt ha
        ((rep ..).mp (vb ▸ eb)) ((rep ..).mp (va ▸ ea)))
  have further : k+1<n := by omega
  have ex := CubicTrap.PentagonFactor.CrossedContacts.pivot_excludes_tip g v inj step cut further (withoutEdge_le _ _ _ contact)
  have nm : m≠k := fun eqv=>ex (eqv ▸ (vm ▸ em))
  have na : a≠k := fun eqv=>ex (eqv ▸ (va ▸ ea))
  have nb : b≠k := fun eqv=>ex (eqv ▸ (vb ▸ eb))
  omega

end CubicTrap.PentagonFactor.CrossedContacts
#print axioms CubicTrap.PentagonFactor.CrossedContacts.mate_detour
#print axioms CubicTrap.PentagonFactor.CrossedContacts.quotient_suffix_forces_return

namespace CubicTrap.HaarPentagon
open PentagonFactor
open private CubicTrap.PentagonFactor.cycle_from_neighbors from PentCore
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem quotient_colour (r : ZMod p) {x y : Block p}
    (a : (frame r).quotientGraph.Adj x y) : ∃t,cross r x t=y := by
  obtain ⟨⟨b,t⟩,lhs,rhs⟩ := a
  exact ⟨t,(congrArg (fun v=>cross r v t) lhs.symm).trans rhs⟩

omit [Fact p.Prime] in
private theorem even_closed (r : ZMod p) {x y : Block p} (w : (frame r).quotientGraph.Walk x y) :
    (w.length%2=0 ∧ x.1=y.1) ∨ (w.length%2=1 ∧ x.1= !y.1) := by
  induction w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons u v z uv w ih =>
    obtain ⟨t,col⟩ := quotient_colour r uv
    have side : (!u.1)=v.1 := congrArg Prod.fst col
    rcases ih with ⟨even,same⟩|⟨odd,diff⟩
    · right; exact ⟨by rw [SimpleGraph.Walk.length_cons]; omega,by rw [←same,←side,Bool.not_not]⟩
    · left; exact ⟨by rw [SimpleGraph.Walk.length_cons]; omega,by
        have h:=congrArg Bool.not (side.trans diff); simpa using h⟩

private theorem four_walk_prime (r : ZMod p) (ord : orderOf r=5) {b : Block p}
    (w : (frame r).quotientGraph.Walk b b) (cycle : w.IsCycle) (four : w.length=4) : p=11 := by
  have ed (t) (ht : t<4) := w.adj_getVert_succ (four ▸ ht)
  have back : w.getVert 4=w.getVert 0 := by rw [←four,w.getVert_length,w.getVert_zero]
  obtain ⟨a,ha⟩ := quotient_colour r (ed 0 (by decide))
  obtain ⟨c,hc⟩ := quotient_colour r (ed 1 (by decide))
  obtain ⟨d,hd⟩ := quotient_colour r (ed 2 (by decide))
  obtain ⟨f,hf⟩ := quotient_colour r (ed 3 (by decide))
  have neq (i j) (il:i<4) (jl:j<4) (ne:i≠j) : w.getVert i≠w.getVert j :=
    fun eqv=>ne (cycle.getVert_injOn' (show i ≤ w.length-1 by omega) (show j ≤ w.length-1 by omega) eqv)
  have cd : c≠d := by
    rintro rfl
    rw [←hc,cross_invol] at hd
    exact neq 1 3 (by decide) (by decide) (by decide) hd
  have df : d≠f := by
    rintro rfl
    rw [←hd,cross_invol] at hf
    exact neq 2 0 (by decide) (by decide) (by decide) (hf.trans back)
  apply square_forces_eleven r ord (w.getVert 0) a c d f cd df
  rw [ha,hc,hd,hf,back]

/-- The order-five prime family has quotient girth at least four, and at least
six away from the unique prime supporting a square. -/
theorem contact_quotient_girth_floor (r : ZMod p) (ord : orderOf r=5) :
    (if p=11 then 4 else 6) ≤ (frame r).quotientGraph.girth := by
  classical
  let H := (frame r).quotientGraph
  have neighbours (b : Block p) : ∃c d,c≠d ∧ H.Adj b c ∧ H.Adj b d := by
    refine ⟨cross r b 0,cross r b 1,?_,⟨(b,0),rfl,rfl⟩,⟨(b,1),rfl,rfl⟩⟩
    intro eqv
    exact (by decide : (0:Fin 5)≠1) (congrArg Prod.snd (simple_ports r ord (b,0) (b,1) rfl eqv))
  obtain ⟨_,w,cy⟩ := CubicTrap.PentagonFactor.cycle_from_neighbors H (false,0) neighbours
  obtain ⟨b,v,simple,len⟩ := (SimpleGraph.exists_girth_eq_length (G:=H)).mpr (fun ac=>ac w cy)
  change (if p=11 then 4 else 6)≤H.girth
  rw [len]
  obtain ⟨even,_⟩ := (even_closed r v).resolve_right (fun eqv=>by
    have bad : b.1= !b.1 := eqv.2
    exact (show ∀s:Bool,s≠ !s by decide) b.1 bad)
  have lo := simple.three_le_length
  by_cases prime : p=11
  · simp only [prime,if_true]; omega
  · simp only [prime,if_false]
    have notfour : v.length≠4 := fun h=>prime (four_walk_prime r ord v simple h)
    omega

/-- A first marked-edge-avoiding contact forces a protected return chord within
ten edges in the 110-vertex graph and fourteen edges at every other prime. -/
theorem prime_suffix_forces_return (r : ZMod p) (ord : orderOf r=5) (v : ℕ → Vertex p)
    {n k : ℕ} {f h : Vertex p} (inj : ∀{a b},a≤n → b≤n → v a=v b → a=b)
    (step : ∀a,a<n → adj r (v a) (v (a+1))=true)
    (span : ∀x,x≠h → ∃i≤n,v i=x) (far : adj r (v n) h≠true)
    (cut : 1<k) (kn : k<n) (short : n≤k+(if p=11 then 10 else 14))
    (unmarked₁ : v n≠f) (unmarked₂ : v n≠mate r f)
    (chord : withoutEdge (adj r) f (mate r f) (v 0) (v k)=true) :
    ∃i<k,withoutEdge (adj r) f (mate r f) (v n) (v i)=true := by
  have floor := contact_quotient_girth_floor r ord
  apply CrossedContacts.quotient_suffix_forces_return (graph r) (frame r) (simple_ports r ord)
    (fun _ _=>Iff.rfl) (egirth_five r ord).ge _ v inj step span far cut kn _ unmarked₁ unmarked₂ chord
  · split at floor <;> omega
  · split at short <;> simp_all <;> omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.contact_quotient_girth_floor
#print axioms CubicTrap.HaarPentagon.prime_suffix_forces_return
