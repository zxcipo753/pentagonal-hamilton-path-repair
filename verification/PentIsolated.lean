import PentFourLocal

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.exists_next CubicTrap.PentEscape.next_used CubicTrap.PentEscape.can_turn CubicTrap.PentEscape.sequence_pairs CubicTrap.PentEscape.Precedes from PentEscape
open private CubicTrap.PentagonFactor.prior_edge CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem extract_chunk {m : α → α} (pre s post : List α) (a b : α)
    (nd : (pre ++ a::(s ++ b::post)).Nodup)
    (ua : Uses (pre ++ a::(s ++ b::post)) a (m a))
    (ub : Uses (pre ++ a::(s ++ b::post)) b (m b))
    (before : pre.getLast? ≠ some (m a)) (after : post.head? ≠ some (m b))
    (ne : m a ≠ b) (dis : m a ≠ m b) : ∃ X, a::(s ++ [b]) = excursion m a X b := by
  have head := ((CubicTrap.Alternating.split_uses pre (s ++ b::post) a _ nd).mp ua).resolve_left before
  cases s with
  | nil => exact (ne (Option.some.inj head).symm).elim
  | cons y s =>
    have yy := Option.some.inj head
    change y = m a at yy
    subst y
    have same : pre ++ a :: (m a :: s ++ b :: post) = (pre++a::m a::s)++b::post := by simp
    rw [same] at nd ub
    have tail := ((CubicTrap.Alternating.split_uses _ post b _ nd).mp ub).resolve_right after
    rcases List.eq_nil_or_concat s with rfl|⟨X,t,rfl⟩
    · have equal : m a=m b := by simpa using tail
      exact (dis equal).elim
    · have e₁ : (pre ++ a :: m a :: X.concat t) = (pre ++ a :: m a :: X) ++ [t] := by simp [List.concat_eq_append]
      rw [e₁,List.getLast?_append_of_ne_nil _ (by simp)] at tail
      have equal : t=m b := Option.some.inj tail
      subst t
      exact ⟨X,by simp [excursion,List.concat_eq_append]⟩

private theorem shape_of_order (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (last : p.getLast?=some (B.f 2))
    (uses : ∀ i, Uses p (B.f i) (g.mate (B.f i)))
    (ord : CubicTrap.PentEscape.Precedes p (B.f 0) (B.f 1) (B.f 4) (B.f 3)) :
    ∃ A X Y, A.getLast?=some (B.f 0) ∧ p = A ++ excursion g.mate (B.f 1) X (B.f 4) ++
      excursion g.mate (B.f 3) Y (B.f 2) := by
  obtain ⟨l,s,t,form⟩ := ord
  rcases List.eq_nil_or_concat t with rfl|⟨u,z,rfl⟩
  · have eqp : p=(l ++ B.f 0 :: B.f 1 :: (s ++ [B.f 4])) ++ [B.f 3] := by simpa using form
    rw [eqp,List.getLast?_append_of_ne_nil _ (by simp)] at last
    have eqv : B.f 3=B.f 2 := Option.some.inj last
    exact ((by decide : (3:Fin 5)≠2) (B.f.injective eqv)).elim
  have eqp : p=(l ++ B.f 0 :: B.f 1 :: (s ++ B.f 4 :: B.f 3 :: u)) ++ [z] := by simpa [List.concat_eq_append] using form
  rw [eqp,List.getLast?_append_of_ne_nil _ (by simp)] at last
  have tz : z=B.f 2 := Option.some.inj last
  subst z
  let A := l++[B.f 0]
  let L := B.f 1::(s++[B.f 4])
  let R := B.f 3::(u++[B.f 2])
  have f₁ : p=A++B.f 1::(s++B.f 4::R) := by simpa [A,L,R,List.concat_eq_append] using form
  have f₂ : p=(A++L)++B.f 3::(u++B.f 2::[]) := by simpa [A,L,R,List.concat_eq_append] using form
  have d {i j : Fin 5} (h : i≠j) : g.mate (B.f i)≠g.mate (B.f j) := fun eqv => h (B.f.injective (g.invol.injective eqv))
  obtain ⟨X,hx⟩ := extract_chunk A s R (B.f 1) (B.f 4) (f₁ ▸ nd) (f₁ ▸ uses 1) (f₁ ▸ uses 4)
    (by simpa [A] using (B.external 1 0).symm) (by simpa [R] using (B.external 4 3).symm)
    (B.external 1 4) (d (by decide))
  obtain ⟨Y,hy⟩ := extract_chunk (A++L) u [] (B.f 3) (B.f 2) (f₂ ▸ nd) (f₂ ▸ uses 3) (f₂ ▸ uses 2)
    (by
      have hh : A++L = (A++B.f 1::s)++[B.f 4] := by simp [L]
      rw [hh,List.getLast?_append_of_ne_nil _ (by simp)]
      exact fun bad => B.external 3 4 (Option.some.inj bad).symm) (by simp) (B.external 3 2) (d (by decide))
  refine ⟨A,X,Y,by simp [A],?_⟩
  rw [←hx,←hy]
  simpa [L] using f₂

/-- Reflect the labelling of a pentagon across the vertex labelled 2. -/
def reflectRim {m : α → α} (B : Rim e m) : Rim e m where
  f := ⟨fun i => B.f (4-i),fun x y eqv => by simpa using B.f.injective eqv⟩
  adj := by
    intro i x
    change e (B.f (4-i)) x=true ↔ _
    rw [B.adj]
    change _ ↔ x=B.f (4-(i-1)) ∨ x=B.f (4-(i+1)) ∨ x=m (B.f (4-i))
    have a : ∀ i:Fin 5,4-i-1=4-(i+1) := by decide
    have b : ∀ i:Fin 5,4-i+1=4-(i-1) := by decide
    rw [a,b,or_left_comm]
  external := fun i j => B.external _ _

/-- Every signature-isolated saturated endpoint admits, up to reflection, the
four-exit excursion decomposition. Only the two rim neighbours of the tip
are required to be internal vertices. -/
theorem isolated_four_port_shape (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (last : p.getLast?=some (B.f 2))
    (used : ∀ i, Uses p (B.f i) (g.mate (B.f i)))
    (mid₁ : ¬ IsEnd p (B.f 1)) (mid₃ : ¬ IsEnd p (B.f 3))
    (alone : ∀ r, Quiet g p r → r=p) :
    ∃ F : Rim e g.mate, (F=B ∨ F=reflectRim B) ∧
      ∃ A X Y, A.getLast?=some (F.f 0) ∧ p = A ++ excursion g.mate (F.f 1) X (F.f 4) ++
        excursion g.mate (F.f 3) Y (F.f 2) := by
  have d {i j : Fin 5} (h : i≠j) : B.f i≠B.f j := fun eqv => h (B.f.injective eqv)
  have tip : IsEnd p (B.f 2) := .inr last
  have no₂ (i : Fin 5) (u : Uses p (B.f i) (B.f 2)) : False :=
    CubicTrap.PentagonFactor.impossible_end nd (B.external 2 i) (used 2) (uses_symm u) tip
  have right {i : Fin 5} (diff : i≠2) (adj : e (B.f 2) (B.f i)=true) :
      CubicTrap.PentEscape.Next p (B.f i) (g.mate (B.f i)) := by
    obtain ⟨y,ny⟩ := CubicTrap.PentEscape.exists_next last (uses_mem (used i)) (d diff)
    by_cases good : y=g.mate (B.f i)
    · simpa only [good] using ny
    · obtain ⟨q,move,tail,bal⟩ := CubicTrap.PentEscape.can_turn last adj ny
      have score := matchCount_neutral g.mate g.invol bal (B.external i 2) (Ne.symm good)
      have quiet : Quiet g p q := .tail .refl ⟨move,(neutral_right g legal move score.symm).1⟩
      have back := alone q quiet
      rw [back,last] at tail
      have yy := Option.some.inj tail
      exact (no₂ i (yy.symm ▸ CubicTrap.PentEscape.next_used ny)).elim
  have r1 := right (i:=1) (by decide) ((B.adj ..).mpr (.inl rfl))
  have r3 := right (i:=3) (by decide) ((B.adj ..).mpr (.inr (.inl rfl)))
  have e1 := (CubicTrap.PentagonFactor.forced_two (a:=B.f 0) (b:=g.mate (B.f 1)) nd (uses_mem (used 1)) mid₁ (by
    intro c edge
    rcases (B.adj 1 c).mp (uses_legal g.symm legal edge) with eq|eq|eq
    · exact .inl eq
    · exact (no₂ 1 (eq ▸ edge)).elim
    · exact .inr eq)).1
  have e3 := (CubicTrap.PentagonFactor.forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) nd (uses_mem (used 3)) mid₃ (by
    intro c edge
    rcases (B.adj 3 c).mp (uses_legal g.symm legal edge) with eq|eq|eq
    · exact (no₂ 3 (eq ▸ edge)).elim
    · exact .inl eq
    · exact .inr eq)).1
  have dir1 := CubicTrap.PentagonFactor.prior_edge nd (B.external 1 0).symm e1 r1
  have dir3 := CubicTrap.PentagonFactor.prior_edge nd (B.external 3 4).symm e3 r3
  rcases CubicTrap.PentEscape.sequence_pairs (d (by decide)) (d (by decide)) (d (by decide)) p dir1 dir3 with ord|ord
  · exact ⟨B,.inl rfl,shape_of_order g B nd last used ord⟩
  · exact ⟨reflectRim B,.inr rfl,shape_of_order g (reflectRim B) nd last (fun i => used (4-i)) ord⟩

/-- A complete local characterization of rooted isolation at a saturated
terminal pentagon. -/
theorem isolated_iff_four_port_shape (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun a b => e a b=true))
    (last : p.getLast?=some (B.f 2))
    (used : ∀ i, Uses p (B.f i) (g.mate (B.f i)))
    (mid₁ : ¬ IsEnd p (B.f 1)) (mid₃ : ¬ IsEnd p (B.f 3)) :
    (∀ r, Quiet g p r → r=p) ↔
    ∃ F : Rim e g.mate, (F=B ∨ F=reflectRim B) ∧
      ∃ A X Y, A.getLast?=some (F.f 0) ∧ p = A ++ excursion g.mate (F.f 1) X (F.f 4) ++
        excursion g.mate (F.f 3) Y (F.f 2) := by
  refine ⟨isolated_four_port_shape g B nd legal last used mid₁ mid₃,?_⟩
  rintro ⟨F,_,A,X,Y,head,rfl⟩
  exact (four_port_neutral_components g F A X Y head nd legal).1

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.isolated_iff_four_port_shape
