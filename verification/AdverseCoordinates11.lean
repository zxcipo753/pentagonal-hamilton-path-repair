import PrimeTricyclicRepair
import ElevenChartFormula
namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal

/-- Changing the origin and orientation of the five physical port colours. -/
def localColour (a : Fin 5) (rev : Bool) (c : Fin 5) : Fin 5 :=
  if rev then a-c else c-a

private def baseColour (a : Fin 5) (rev : Bool) (c : Fin 5) : Fin 5 :=
  if rev then a-c else c+a

def localParameter (r : ZMod 11) (rev : Bool) : ZMod 11 := if rev then r⁻¹ else r

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem scale_table : ∀(r : Fin 11) (a c : Fin 5) (v : Bool),
    (r : ZMod 11)^5=1 → (r : ZMod 11)≠1 →
    port (localParameter r v) (localColour a v c)=port r c*(port r a)⁻¹ := by
  intro r a c v pow5 _
  have inv (x : ZMod 11) (hx : x ^ 5 = 1) : x⁻¹ = x^4 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by simpa [pow_succ, mul_comm] using hx)
  have pk : (port (p:=11) (r : ZMod 11) a)^5=1 := by
    change ((r : ZMod 11)^a.val)^5=1
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow5, one_pow]
  rw [inv (port (p:=11) (r : ZMod 11) a) pk]
  unfold localParameter
  rw [inv _ pow5]
  exact (show ∀(r : Fin 11) (a c : Fin 5) (v : Bool), (r : ZMod 11)^5=1 →
    port (p:=11) (if v then (r : ZMod 11)^4 else (r : ZMod 11)) (localColour a v c)=port (p:=11) (r : ZMod 11) c*(port (p:=11) (r : ZMod 11) a)^4 from by decide +kernel) r a c v pow5

private def signedCoord (s : Bool) (x : ZMod 11) : ZMod 11 := if s then -x else x

/-- Coordinate isomorphism taking a designated port to the zero port of
the left zero block. -/
def localVertex (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (rev : Bool) :
    Vertex 11 ≃ Vertex 11 where
  toFun x := ((xor x.1.1 a.1.1,signedCoord a.1.1 (x.1.2-a.1.2)*(port r a.2)⁻¹),
    localColour a.2 rev x.2)
  invFun x := ((xor x.1.1 a.1.1,a.1.2+signedCoord a.1.1 (x.1.2*port r a.2)),baseColour a.2 rev x.2)
  left_inv := by
    rintro ⟨⟨s,x⟩,i⟩
    rcases a with ⟨⟨b,y⟩,k⟩
    have nz : r≠0 := by rintro rfl; have bad : (0 : ZMod 11)^5=1 := ord ▸ pow_orderOf_eq_one _; norm_num at bad
    have pos : port r k≠0 := pow_ne_zero _ nz
    cases b <;> cases s <;> cases rev <;>
      simp [signedCoord,localColour,baseColour,mul_assoc,pos]
  right_inv := by
    rintro ⟨⟨s,x⟩,i⟩
    rcases a with ⟨⟨b,y⟩,k⟩
    have nz : r≠0 := by rintro rfl; have bad : (0 : ZMod 11)^5=1 := ord ▸ pow_orderOf_eq_one _; norm_num at bad
    have pos : port r k≠0 := pow_ne_zero _ nz
    cases b <;> cases s <;> cases rev <;>
      simp [signedCoord,localColour,baseColour,mul_assoc,pos]

theorem local_mate (r : ZMod 11) (ord : orderOf r=5) (a x : Vertex 11) (rev : Bool) :
    localVertex r ord a rev (mate r x)=mate (localParameter r rev) (localVertex r ord a rev x) := by
  rcases a with ⟨⟨b,y⟩,k⟩
  rcases x with ⟨⟨s,x⟩,i⟩
  have r1 : r≠1 := by rintro rfl; norm_num at ord
  have scale := scale_table (⟨r.val,ZMod.val_lt r⟩ : Fin 11) k i rev (ord ▸ pow_orderOf_eq_one r) r1
  change port (localParameter r rev) (localColour k rev i)=port r i*(port r k)⁻¹ at scale
  cases b <;> cases s <;> simp [localVertex,mate,cross,signedCoord,scale] <;> ring

theorem local_adj (r : ZMod 11) (ord : orderOf r=5) (a x y : Vertex 11) (rev : Bool) :
    adj (localParameter r rev) (localVertex r ord a rev x) (localVertex r ord a rev y)=adj r x y := by
  apply Bool.eq_iff_iff.mpr
  rw [(frame _).adj,(frame _).adj]
  change (_=mate _ _ ∨ _=_ ∧ (_=_+1 ∨ _=_+1)) ↔ (y=mate r x ∨ x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1))
  rw [←local_mate r ord a x rev,(localVertex r ord a rev).injective.eq_iff]
  apply or_congr_right
  have col : ∀(a i j : Fin 5) (rev : Bool),
      (localColour a rev j=localColour a rev i+1 ∨ localColour a rev i=localColour a rev j+1) ↔
      j=i+1 ∨ i=j+1 := by decide
  apply and_congr _ (col _ _ _ rev)
  change (localVertex r ord a rev x).1=(localVertex r ord a rev y).1 ↔ x.1=y.1
  constructor
  · intro same
    let v : Vertex 11 := (y.1,x.2)
    have eqv : x=v := (localVertex r ord a rev).injective (Prod.ext same rfl)
    exact (show x.1=v.1 from congrArg Prod.fst eqv)
  · intro same
    change (fun b : Block 11=> (xor b.1 a.1.1,signedCoord a.1.1 (b.2-a.1.2)*(port r a.2)⁻¹)) x.1 = _
    rw [same]
    rfl

private theorem rim_colours (r : ZMod 11) (D : Rim (adj r) (mate r)) :
    ∃ rev : Bool,∀j,localColour (D.f 0).2 rev (D.f j).2=j := by
  let c (j : Fin 5) := (D.f j).2
  have inj : Function.Injective c := fun i j eqv=>D.f.injective (Prod.ext
    ((CubicTrap.PentagonFactor.rim_blocks (frame r) D i).trans
      (CubicTrap.PentagonFactor.rim_blocks (frame r) D j).symm) eqv)
  have step (i : Fin 5) : c (i+1)=c i+1 ∨ c i=c (i+1)+1 := by
    have ed := (D.adj i _).mpr (.inr (.inl rfl))
    exact (((frame r).adj ..).mp ed).resolve_left (Ne.symm (D.external i (i+1))) |>.2
  have check : ∀c : Fin 5 → Fin 5,Function.Injective c →
      (∀i,c (i+1)=c i+1 ∨ c i=c (i+1)+1) → ∃v : Bool,∀i,localColour (c 0) v (c i)=i := by
    set_option maxRecDepth 30000 in
    decide +kernel
  exact check c inj step

/-- The path model only needs the two hole colours zero and four after
putting the outer pentagon in its prescribed cyclic orientation. -/
theorem adverse_local_coordinates (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) :
    ∃v : Bool, let E:=localVertex r ord (D.f 0) v
      let r' := localParameter r v
      orderOf r'=5 ∧ (∀j,E (D.f j)=((false,0),j)) ∧
      ∃k : Fin 5, (k=0 ∨ k=4) ∧ E h=mate r' ((mate r' ((false,0),2)).1,k) := by
  obtain ⟨v,label⟩ := rim_colours r D
  obtain ⟨u,inner⟩ := rim_colours r H
  let E := localVertex r ord (D.f 0) v
  have ord' : orderOf (localParameter r v)=5 := by
    cases v
    · exact ord
    · apply Eq.trans _ ord
      apply orderOf_eq_orderOf_iff.mpr
      intro n
      change (r⁻¹)^n=1 ↔ r^n=1
      rw [inv_pow, inv_eq_one]
  have Drow (j : Fin 5) : E (D.f j)=((false,0),j) := by
    apply Prod.ext _ (label j)
    change (xor (D.f j).1.1 (D.f 0).1.1,signedCoord (D.f 0).1.1 ((D.f j).1.2-(D.f 0).1.2)*_) = _
    have same : (D.f j).1=(D.f 0).1 := CubicTrap.PentagonFactor.rim_blocks (frame r) D j
    rw [same]; cases (D.f 0).1.1 <;> simp [signedCoord]
  refine ⟨v,ord',Drow,localColour (D.f 0).2 v (H.f 0).2,?_,?_⟩
  · have two : localColour (D.f 0).2 v (H.f i).2=2 :=
      (congrArg (fun x : Vertex 11=>localColour (D.f 0).2 v x.2) outer).trans (label 2)
    exact (show ∀a b c i : Fin 5,∀u v : Bool, i=2 ∨ i=3 →
      localColour b u c=i → localColour a v c=2 → localColour a v b=0 ∨ localColour a v b=4 by decide)
      _ _ _ _ _ _ far (inner i) two
  · have atF : E (H.f i)=mate (localParameter r v) ((false,0),2) := by
      have eqv := congrArg (mate (localParameter r v)) ((local_mate r ord (D.f 0) (H.f i) v).symm.trans (outer ▸ Drow 2))
      simpa [E,mate,cross_invol] using eqv
    rw [←center,local_mate,←atF]
    congr 1
    refine Prod.ext ?_ rfl
    change (fun b : Block 11=> (xor b.1 (D.f 0).1.1,signedCoord (D.f 0).1.1 (b.2-(D.f 0).1.2)*_)) (H.f 0).1=_
    rw [←show (H.f i).1=(H.f 0).1 from CubicTrap.PentagonFactor.rim_blocks (frame r) H i]
    rfl

/-- Mapping to the local chart preserves a simple path through all but its hole. -/
theorem local_path_data (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (h : Vertex 11) (nd : P.Nodup) (legal : EdgeChain (adj r) P)
    (span : ∀x,x∈P ↔ x≠h) :
    let E := localVertex r ord a v
    (P.map E).Nodup ∧ EdgeChain (adj (localParameter r v)) (P.map E) ∧
      (∀y,y∈P.map E ↔ y≠E h) ∧ P.length=109 := by
  classical
  let E := localVertex r ord a v
  have card : P.toFinset=Finset.univ.erase h := by
    ext x
    simp [span]
  have size : P.length=109 := by
    have fact : Fintype.card (Vertex 11)=110 := by decide
    have c := congrArg Finset.card card
    simpa [List.toFinset_card_of_nodup nd,Finset.card_erase_of_mem,Finset.card_univ,fact] using c
  refine ⟨nd.map E.injective,?_,?_,size⟩
  · apply (List.chain'_map E).mpr
    exact legal.imp (fun x y ed=>(local_adj r ord a x y v).trans ed)
  · intro y
    have eqv : y∈P.map E ↔ E.symm y∈P := by
      constructor
      · intro mem
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        simpa using hx
      · intro mem
        exact List.mem_map.mpr ⟨_,mem,E.apply_symm_apply y⟩
    rw [eqv,span]
    exact not_congr ⟨fun eqv=>(E.apply_symm_apply y).symm.trans (congrArg E eqv),
      fun eqv=> by rw [eqv,E.symm_apply_apply]⟩

open private map_rightMoves from Transport

private theorem chart_rotations {r s : ZMod 11} (E : Vertex 11 ≃ Vertex 11)
    (ok : ∀x y,adj s (E x) (E y)=adj r x y) {P Q : List (Vertex 11)} {m : ℕ}
    (trace : Rotations (adj r) m P Q) :
    Rotations (adj s) m (P.map E) (Q.map E) := by
  have moves (A : List (Vertex 11)) : rightMoves (adj s) (A.map E) =
      (rightMoves (adj r) A).map (List.map E) :=
    map_rightMoves _ _ _ _ (fun _ _ _ _ => (ok ..).symm)
  induction trace with
  | start => exact .start
  | right _ pivot ih => exact .right ih (by rw [moves]; exact List.mem_map_of_mem pivot)
  | left _ pivot ih =>
    rw [List.map_reverse]
    apply Rotations.left ih
    rw [←List.map_reverse,moves]
    exact List.mem_map_of_mem pivot

/-- Returning a normalized schedule preserves its length, both rotation
directions, and adjacency of the final exposed port to the physical hole. -/
theorem local_rotate_back (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (h : Vertex 11) {m : ℕ} {Q : List (Vertex 11)} {z : Vertex 11}
    (trace : Rotations (adj (localParameter r v)) m (P.map (localVertex r ord a v)) Q)
    (tip : IsEnd Q z) (contact : adj (localParameter r v) z (localVertex r ord a v h)=true) :
    ∃U w, Rotations (adj r) m P U ∧ IsEnd U w ∧ adj r w h=true := by
  let E := localVertex r ord a v
  have back (x y : Vertex 11) : adj r (E.symm x) (E.symm y)=adj (localParameter r v) x y := by
    simpa only [E,Equiv.apply_symm_apply] using (local_adj r ord a (E.symm x) (E.symm y) v).symm
  have t := chart_rotations E.symm back trace
  refine ⟨Q.map E.symm,E.symm z,?_,?_,?_⟩
  · simpa [List.map_map,Function.comp_def,E] using t
  · rcases tip with hd|tl
    · left; simp [hd]
    · right; simp [tl]
  · simpa only [Equiv.symm_apply_apply] using (back z (E h)).trans contact

/-- A path whose endpoint can be rotated to a neighbour of the hole
admits a physical repair with zero exchanged edges. -/
theorem eleven_endpoint_repair (r : ZMod 11) (h : Vertex 11) {P U : List (Vertex 11)}
    {m : ℕ} {z : Vertex 11} (nd : P.Nodup) (legal : EdgeChain (adj r) P)
    (span : ∀x,x∈P ↔ x≠h) (trace : Rotations (adj r) m P U)
    (tip : IsEnd U z) (contact : adj r z h=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  exact TwoExchangeExposure.full (graph r) h (fun _ _=>Iff.rfl) nd span
    ⟨U,U,trace.reach,.refl _,⟨edges U,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path (frame r).symm legal trace.reach,U,z,.start,tip,contact⟩

open private CubicTrap.Alternating.peel_uses from LadderDegree
open ElevenAtlasCoverage (step nbhd hole)
open OriginalContact110 (lab vtx)

private theorem vertex_code (u : Vertex 11) : vtx (lab u)=u :=
  (show ∀u : Vertex 11,vtx (lab u)=u from by decide +kernel) u

private theorem label_code {n : Nat} (bound : n<110) : lab (vtx n)=n :=
  (show ∀j : Fin 110,lab (vtx j.val)=j.val from by decide +kernel) ⟨n,bound⟩

private theorem label_properties (u : Vertex 11) : lab u<110 ∧ lab u%5=u.2.val :=
  (show ∀u : Vertex 11,lab u<110 ∧ lab u%5=u.2.val from by decide +kernel) u

private theorem mate_code (r : ZMod 11) (x : Vertex 11) : step r.val (lab x) 2=lab (mate r x) :=
  (show ∀(s : Fin 11) (x : Vertex 11),step s.val (lab x) 2=lab (mate (p:=11) (s : ZMod 11) x)
    from by decide +kernel) (⟨r.val,ZMod.val_lt r⟩ : Fin 11) x

private theorem rim_codes (x : Vertex 11) : step 0 (lab x) 0=lab (x.1,x.2-1) ∧
    step 0 (lab x) 1=lab (x.1,x.2+1) :=
  (show ∀x : Vertex 11,step 0 (lab x) 0=lab (x.1,x.2-1) ∧
    step 0 (lab x) 1=lab (x.1,x.2+1) from by decide +kernel) x

theorem chart_neighbours (r : ZMod 11) (x y : Vertex 11) (ed : adj r x y=true) :
    lab y∈nbhd r.val (lab x) := by
  obtain same|⟨block,left|right⟩ := (graph_adj r x y).mp ed
  · rw [same,←mate_code]
    simp [nbhd]
  · have hit : y=(x.1,x.2+1) := Prod.ext block.symm left
    rw [hit,←(rim_codes x).2]
    exact .tail _ (.head _)
  · have hit : y=(x.1,x.2-1) := Prod.ext block.symm (show y.2=x.2-1 from by rw [right]; simp)
    rw [hit,←(rim_codes x).1]
    exact .head _

theorem chart_hole_code (r : ZMod 11) (k : Fin 5) :
    lab (ElevenAtlas.atlasHole r k.val)=hole r.val k.val :=
  (show ∀(s : Fin 11) (l : Fin 5),lab (ElevenAtlas.atlasHole (s : ZMod 11) l.val)=hole s.val l.val
    from by decide +kernel) (⟨r.val,ZMod.val_lt r⟩ : Fin 11) k

private theorem collect_pair {α : Type} {U : List α} {q : α → Nat} {x y : Nat}
    (pair : (x,y)∈(U.map q).zip (U.map q).tail) :
    ∃u w, q u=x ∧ q w=y ∧ Uses U u w ∧ (u,w)∈U.zip U.tail := by
  induction U with
  | nil => simp at pair
  | cons a A ih =>
    cases A with
    | nil => simp at pair
    | cons b T =>
      simp only [List.map_cons,List.tail_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at pair
      rcases pair with ⟨rfl,rfl⟩|rest
      · exact ⟨a,b,rfl,rfl,(CubicTrap.Alternating.peel_uses ..).mpr (.inl (.inl ⟨rfl,rfl⟩)),.head _⟩
      · obtain ⟨u,w,hu,hw,used,pair⟩ := ih rest
        exact ⟨u,w,hu,hw,(CubicTrap.Alternating.peel_uses ..).mpr (.inr used),.tail _ pair⟩

private theorem edge_of_pair {r : ZMod 11} {U : List (Vertex 11)} {u w : Vertex 11}
    (legal : EdgeChain (adj r) U) (pair : (u,w)∈U.zip U.tail) : adj r u w=true := by
  induction U with
  | nil => simp at pair
  | cons a A ih =>
    cases A with
    | nil => simp at pair
    | cons b T =>
      rcases List.mem_cons.mp pair with eqv|rest
      · cases eqv; exact (List.chain'_cons.mp legal).1
      · exact ih (List.chain'_cons.mp legal).2 rest

/-- The finite atlas receives ordinary labels for a charted physical path.
The forbidden matching colour is transported with the port orientation. -/
theorem local_label_conditions (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (P : List (Vertex 11)) (h : Vertex 11) (c : Fin 5)
    (nd : P.Nodup) (legal : EdgeChain (adj r) P) (span : ∀x,x∈P ↔ x≠h)
    (clean : ∀x : Vertex 11,x.2=c → ¬Uses P x (mate r x)) :
    let E := localVertex r ord a v
    let s := localParameter r v
    let L := (P.map E).map lab
    L.Nodup ∧ L.length=109 ∧ (∀x,x∈L ↔ x<110 ∧ x≠lab (E h)) ∧
      (∀x y,(x,y)∈L.zip L.tail → y∈nbhd s.val x) ∧
      (∀x,x%5=(localColour a.2 v c).val → (x,step s.val x 2)∉L.zip L.tail) := by
  let E := localVertex r ord a v
  let s := localParameter r v
  let L := (P.map E).map lab
  obtain ⟨nd',_,span',size⟩ := local_path_data r ord a v P h nd legal span
  have inj : Function.Injective lab := Function.LeftInverse.injective vertex_code
  have labmem (n : Nat) : n∈L ↔ n<110 ∧ n≠lab (E h) := by
    constructor
    · intro mem
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      exact ⟨(label_properties u).1,fun eqv=>(span' u).mp hu (inj eqv)⟩
    · rintro ⟨small,diff⟩
      have hn := label_code small
      exact List.mem_map.mpr ⟨vtx n,(span' _).mpr (fun eqv=>diff (hn.symm.trans (congrArg lab eqv))),hn⟩
  refine ⟨nd'.map inj,by simpa using size,labmem,?_,?_⟩
  · intro x y pair
    change (x,y)∈L.zip L.tail at pair
    simp only [L,List.map_map] at pair
    obtain ⟨u,w,rfl,rfl,_,actual⟩ := collect_pair pair
    exact chart_neighbours s (E u) (E w) ((local_adj r ord a u w v).trans (edge_of_pair legal actual))
  · intro x same pair
    change (x,step s.val x 2)∈L.zip L.tail at pair
    simp only [L,List.map_map] at pair
    obtain ⟨u,w,cu,cw,used,_⟩ := collect_pair pair
    change lab (E u)=x at cu
    change lab (E w)=step s.val x 2 at cw
    rw [←cu,mate_code,← local_mate r ord a u v] at cw
    have mateEq : w=mate r u := E.injective (inj cw)
    have cc : u.2=c := by
      rw [←cu,(label_properties (E u)).2] at same
      have eqc : localColour a.2 v u.2=localColour a.2 v c := Fin.ext same
      exact (show ∀(i : Fin 5)(b : Bool),Function.Injective (localColour i b) from by decide) _ _ eqc
    exact clean u cc (mateEq ▸ used)

/-- The adverse four-port segment is a directed consecutive segment in
the normalized list, followed by at least one further physical label. -/
theorem local_label_strip (r : ZMod 11) (ord : orderOf r=5) (a : Vertex 11) (v : Bool)
    (D : Rim (adj r) (mate r)) (K R : List (Vertex 11))
    (row : ∀j,localVertex r ord a v (D.f j)=((false,0),j))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nonempty : R≠[]) :
    let E := localVertex r ord a v
    let P := K++D.f 2::D.f 3::D.f 4::R
    let L := (P.map E).map lab
    L.head?=some 0 ∧ ∃U y T,L=U++1::2::3::4::y::T := by
  let E := localVertex r ord a v
  have codes (j : Fin 5) : lab (E (D.f j))=j.val := by
    change lab (localVertex r ord a v (D.f j))=j.val
    rw [row]
    exact (show ∀i : Fin 5,lab ((false,0),i)=i.val from by decide) j
  obtain ⟨A,kform⟩ := List.getLast?_eq_some_iff.mp last
  cases R with
  | nil => contradiction
  | cons z T =>
    refine ⟨?_,(A.map E).map lab,lab (E z),(T.map E).map lab,?_⟩
    · cases K with
      | nil => simp at head
      | cons u K =>
        obtain rfl := Option.some.inj head
        exact congrArg some (codes 0)
    · simp only [kform,List.concat_eq_append,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
      simp only [codes,E] at *
      rfl

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.adverse_local_coordinates

#print axioms CubicTrap.HaarPentagon.local_label_conditions
#print axioms CubicTrap.HaarPentagon.local_label_strip
#print axioms CubicTrap.HaarPentagon.local_rotate_back
#print axioms CubicTrap.HaarPentagon.eleven_endpoint_repair
