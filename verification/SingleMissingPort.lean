import ShieldArrival
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentEscape.listing from PentEscapeFrame
variable {α ι : Type} {e : α → α → Bool}

private theorem one_real_turn (g : Frame α ι e) {A : List α} {f : α}
    (nd : A.Nodup) (leg : EdgeChain e A) (last : A.getLast?=some f)
    (long : 2≤A.length) (absent : g.mate f∉A)
    (closedN : ∀v,e f v=true → v≠g.mate f → v∈A) :
    ∃T,T≠A ∧ T∈rightMoves e A ∧ ∀V∈rightMoves e A,V=A ∨ V=T := by
  let B:=frameRim g f
  have base : B.f 0=f := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have adj : ∀v,e f v=true ↔ v=B.f 4 ∨ v=B.f 1 ∨ v=g.mate f := by
    intro v; simpa only [←base] using B.adj 0 v
  have cover : ∀v∈A,e f v=true → v=B.f 4 ∨ v=B.f 1 := by
    intro v inside edge
    rcases (adj v).mp edge with h|h|rfl
    · exact .inl h
    · exact .inr h
    · exact (absent inside).elim
  have inR (i : Fin 5) (edge : e f (B.f i)=true) : B.f i∈A := closedN _ edge
    (fun eqv => B.external 0 i (base ▸ eqv.symm))
  obtain ⟨a,pa⟩ := List.getLast?_eq_some_iff.mp last
  rcases List.eq_nil_or_concat a with rfl|⟨l,w,hs⟩
  · simp [pa] at long
  have hp : A=l++w::[f] := by simp [pa,hs,List.concat_eq_append]
  have wmem : w∈A := by simp [hp]
  have edge := (List.chain'_cons.mp (List.chain'_append.mp (hp ▸ leg)).2.1).1
  have wh : Pivot e A f w f A := ⟨last,g.symm _ _ edge,l,[],hp,by simpa using hp⟩
  have go (x : α) (ne : x≠w) (xf : x≠f) (xm : x∈A) (ed : e f x=true)
      (only : ∀v∈A,e f v=true → v=w ∨ v=x) :
      ∃T,T≠A ∧ T∈rightMoves e A ∧ ∀V∈rightMoves e A,V=A ∨ V=T := by
    obtain ⟨y,T,turn⟩ := pivot_at last xm xf ed
    refine ⟨T,?_,turn.move,?_⟩
    · rintro rfl; exact ne (pivot_from_output nd turn wh)
    · intro V mv
      obtain ⟨v,z,m⟩ := move_data last (g.loopless _) mv
      have vm : v∈A := by obtain ⟨l',t',aa,_⟩:=m.2.2;simp [aa]
      rcases only v vm m.2.1 with rfl|rfl
      · exact .inl (pivot_unique nd m wh).2
      · exact .inr (pivot_unique nd m turn).2
  have one := (adj (B.f 1)).mpr (.inr (.inl rfl))
  have four := (adj (B.f 4)).mpr (.inl rfl)
  rcases cover w wmem wh.2.1 with w4|w1
  · apply go (B.f 1)
    · exact fun h => (by decide : (1:Fin 5)≠4) (B.f.injective (h.trans w4))
    · exact fun h => (by decide : (1:Fin 5)≠0) (B.f.injective (h.trans base.symm))
    · exact inR 1 one
    · exact one
    · exact fun v m a => w4 ▸ cover v m a
  · apply go (B.f 4)
    · exact fun h => (by decide : (4:Fin 5)≠1) (B.f.injective (h.trans w1))
    · exact fun h => (by decide : (4:Fin 5)≠0) (B.f.injective (h.trans base.symm))
    · exact inR 4 four
    · exact four
    · exact fun v m a => w1 ▸ (cover v m a).symm

/-- A quiet component with just one missing incident port has an actual exit
at a different port. Add its missing half-edge back as a formal boundary
edge; parity forces a second boundary, which is a rotation. -/
theorem single_missing_departure (g : Frame α ι e) {A : List α} {f : α}
    (nd : A.Nodup) (leg : EdgeChain e A) (last : A.getLast?=some f)
    (long : 2≤A.length) (absent : g.mate f∉A)
    (closedN : ∀ Q z, Quiet g A Q → Q.getLast?=some z → ∀v,e z v=true →
      v∈Q ∨ z=f ∧ v=g.mate f) :
    ∃ u R T, Quiet g A R ∧ Cross g R T u := by
  classical
  let S := A.permutations.toFinset.filter (Quiet g A)
  let real := fun r : List α => (rightMoves e r).toFinset.erase r
  let N := fun r : List α => if r=A then insert [] (real r) else real r
  have ms {r} : r∈S ↔ Quiet g A r := by
    simp only [S,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun h => ⟨reach_perm h.root.reach,h⟩⟩
  have props {r} (h : r∈S) := reach_perm (ms.mp h).root.reach
  have mn {r t} : t∈N r ↔ (t≠r ∧ t∈rightMoves e r) ∨ (r=A ∧ t=[]) := by
    by_cases eqv : r=A <;> simp [N,real,eqv,or_comm,and_comm]
  have nempty {r} (h : r∈S) : r≠[] := by intro eqv; have := (props h).length_eq; simp [eqv] at this;omega
  have noempty : []∉S := fun h => nempty h rfl
  have aS : A∈S := ms.mpr .refl
  have sym : ∀r∈S,∀t∈S,t∈N r → r∈N t := by
    intro r hr t ht mv
    obtain ⟨ne,step⟩ := (mn.mp mv).resolve_right (fun h => nempty ht h.2)
    exact mn.mpr (.inl ⟨ne.symm,right_move_inverse g.symm (reach_path g.symm leg (ms.mp hr).root.reach)
      (List.getLast?_eq_getLast (nempty hr)) (g.loopless _) step⟩)
  have loop : ∀r∈S,r∉N r := fun r hr h =>
    (mn.mp h).elim (fun t => t.1 rfl) (fun t => nempty hr t.2)
  have degree : ∀r∈S,(N r).card=2 := by
    intro r hr
    by_cases eqv : r=A
    · subst r
      obtain ⟨T,ta,rt,only⟩ := one_real_turn g nd leg last long absent (fun v edge diff =>
        (closedN A f .refl last v edge).resolve_right (fun z => diff z.2))
      have nT : T≠[] := by intro emp; have v:= (reach_perm (Reach.right Reach.start rt)).length_eq; simp [emp] at v;omega
      have set : N A={[],T} := by
        ext t; rw [mn]; simp only [Finset.mem_insert,Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun s => .inr ((only t s.2).resolve_left s.1)) (fun s => .inl s.2),
          fun h => h.elim (fun s => .inr ⟨trivial,s⟩) (fun s => .inl (s ▸ ⟨ta,rt⟩))⟩
      simp [set,nT.symm]
    · let z:=r.getLast (nempty hr)
      have rz : r.getLast?=some z := List.getLast?_eq_getLast _
      have pm:=props hr
      have legal:=reach_path g.symm leg (ms.mp hr).root.reach
      have nef : z≠f := fun h => eqv (path_rigidity g (pm.nodup_iff.mpr nd) nd legal leg pm
        (ms.mp hr).root.head (rz.trans (h ▸ last.symm)) (ms.mp hr).signature.symm)
      obtain ⟨a,b,ab,ar,br,ra,rb,only⟩ := proper_right_two_frame g (pm.nodup_iff.mpr nd)
        legal rz (by rw [pm.length_eq];exact long) (fun x ed =>
          (closedN r z (ms.mp hr) rz x ed).resolve_right (fun t => nef t.1))
      have set : N r={a,b} := by
        ext t; rw [mn];simp only [eqv,false_and,or_false,Finset.mem_insert,Finset.mem_singleton]
        exact ⟨fun ⟨ne,m⟩ => (only t m).resolve_left ne,
          fun h => h.elim (fun s => s ▸ ⟨ar,ra⟩) (fun s => s ▸ ⟨br,rb⟩)⟩
      simp [set,ab]
  obtain ⟨r,hr,t,ht,rt,realEdge⟩ := second_boundary S N sym loop degree aS noempty
    (mn.mpr (.inr ⟨rfl,rfl⟩))
  have step := (mn.mp rt).resolve_right (fun s => realEdge (Prod.ext s.1 s.2))
  have cr := cross_of_move g ((props hr).nodup_iff.mpr nd) (reach_path g.symm leg (ms.mp hr).root.reach)
    step.2 (fun eqv => ht (ms.mpr ((ms.mp hr).tail ⟨step.2,eqv⟩)))
  obtain ⟨u,cu⟩ := cr
  exact ⟨u,r,t,ms.mp hr,cu⟩
end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.single_missing_departure
