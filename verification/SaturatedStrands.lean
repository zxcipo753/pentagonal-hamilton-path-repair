import PentIsolated

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.Precedes
  CubicTrap.PentEscape.sequence_pairs from PentEscape
open private CubicTrap.PentagonFactor.extract_chunk from PentIsolated
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end
  CubicTrap.PentagonFactor.used_oriented from PentSaturation

variable {α ι : Type} {e : α → α → Bool}

private theorem strands_of_order (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    {k a b c d : Fin 5} (neq : [k,a,b,c,d].Nodup)
    (nd : p.Nodup) (last : p.getLast?=some (B.f d))
    (used : ∀i, Uses p (B.f i) (g.mate (B.f i)))
    (ord : CubicTrap.PentEscape.Precedes p (B.f k) (B.f a) (B.f b) (B.f c)) :
    ∃ A X Y, A.getLast?=some (B.f k) ∧ p=A++excursion g.mate (B.f a) X (B.f b)++
      excursion g.mate (B.f c) Y (B.f d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at neq
  obtain ⟨l,s,t,form⟩ := ord
  rcases List.eq_nil_or_concat t with rfl|⟨u,z,rfl⟩
  · have eqp : p=(l ++ B.f k :: B.f a :: (s ++ [B.f b])) ++ [B.f c] := by simpa using form
    rw [eqp,List.getLast?_append_of_ne_nil _ (by simp)] at last
    have zz : B.f c=B.f d := Option.some.inj last
    have eqcd := B.f.injective zz
    exact (show c≠d by tauto) eqcd |>.elim
  have eqp : p=(l ++ B.f k :: B.f a :: (s ++ B.f b :: B.f c :: u)) ++ [z] := by
    simpa [List.concat_eq_append] using form
  rw [eqp,List.getLast?_append_of_ne_nil _ (by simp)] at last
  have tz : z=B.f d := Option.some.inj last
  subst z
  let A := l++[B.f k]
  let L := B.f a::(s++[B.f b])
  let R := B.f c::(u++[B.f d])
  have f₁ : p=A++B.f a::(s++B.f b::R) := by simpa [A,L,R,List.concat_eq_append] using form
  have f₂ : p=(A++L)++B.f c::(u++B.f d::[]) := by simpa [A,L,R,List.concat_eq_append] using form
  have diff {i j : Fin 5} (h : i≠j) : g.mate (B.f i)≠g.mate (B.f j) :=
    fun eqv => h (B.f.injective (g.invol.injective eqv))
  obtain ⟨X,hx⟩ := CubicTrap.PentagonFactor.extract_chunk A s R (B.f a) (B.f b) (f₁ ▸ nd)
    (f₁ ▸ used a) (f₁ ▸ used b) (by simpa [A] using (B.external a k).symm)
    (by simpa [R] using (B.external b c).symm) (B.external a b) (diff (by tauto))
  obtain ⟨Y,hy⟩ := CubicTrap.PentagonFactor.extract_chunk (A++L) u [] (B.f c) (B.f d) (f₂ ▸ nd)
    (f₂ ▸ used c) (f₂ ▸ used d) (by
      have hh : A++L = (A++B.f a::s)++[B.f b] := by simp [L]
      rw [hh,List.getLast?_append_of_ne_nil _ (by simp)]
      exact fun bad => B.external c b (Option.some.inj bad).symm) (by simp)
    (B.external c d) (diff (by tauto))
  refine ⟨A,X,Y,by simp [A],?_⟩
  rw [←hx,←hy]
  simpa [L] using f₂

/-- Cutting both used rim edges of a saturated terminal pentagon decomposes
the actual path into its root-linked strand and two exterior excursions.
The five ports in their path order are recorded, including both rim joins. -/
theorem saturated_strands (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 0)) (used : ∀i, Uses p (B.f i) (g.mate (B.f i)))
    (mid₁ : ¬ IsEnd p (B.f 1)) (mid₄ : ¬ IsEnd p (B.f 4)) :
    ∃ (k a b c : Fin 5) (A X Y : List α), [k,a,b,c,0].Nodup ∧
      (a=k-1 ∨ a=k+1) ∧ (c=b-1 ∨ c=b+1) ∧ A.getLast?=some (B.f k) ∧
      p=A++excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f c) Y (B.f 0) := by
  have tip : IsEnd p (B.f 0) := .inr last
  have no0 (i) (h : Uses p (B.f i) (B.f 0)) :=
    CubicTrap.PentagonFactor.impossible_end nd (B.external 0 i) (used 0) (uses_symm h) tip
  have left := (CubicTrap.PentagonFactor.forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) nd
    (uses_mem (used 1)) mid₁ (by
    intro x u
    rcases (B.adj 1 x).mp (uses_legal g.symm legal u) with h|h|h
    · exact (no0 1 (h ▸ u)).elim
    · exact .inl h
    · exact .inr h)).1
  have right := (CubicTrap.PentagonFactor.forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) nd
    (uses_mem (used 4)) mid₄ (by
    intro x u
    rcases (B.adj 4 x).mp (uses_legal g.symm legal u) with h|h|h
    · exact .inl h
    · exact (no0 4 (h ▸ u)).elim
    · exact .inr h)).1
  let Target := ∃ (k a b c : Fin 5) (A X Y : List α), [k,a,b,c,0].Nodup ∧
      (a=k-1 ∨ a=k+1) ∧ (c=b-1 ∨ c=b+1) ∧ A.getLast?=some (B.f k) ∧
      p=A++excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f c) Y (B.f 0)
  change Target
  have build (k a b c : Fin 5) (uniq : [k,a,b,c,0].Nodup)
      (adj1 : a=k-1 ∨ a=k+1) (adj2 : c=b-1 ∨ c=b+1)
      (order : CubicTrap.PentEscape.Precedes p (B.f k) (B.f a) (B.f b) (B.f c)) : Target := by
    obtain ⟨A,X,Y,hA,shape⟩ := strands_of_order g B uniq nd last used order
    exact ⟨k,a,b,c,A,X,Y,uniq,adj1,adj2,hA,shape⟩
  have diff {i j : Fin 5} (h : i≠j) : B.f i≠B.f j := fun eqv => h (B.f.injective eqv)
  rcases CubicTrap.PentagonFactor.used_oriented left with l|l <;>
    rcases CubicTrap.PentagonFactor.used_oriented right with r|r <;>
    rcases CubicTrap.PentEscape.sequence_pairs (diff (by decide)) (diff (by decide))
      (diff (by decide)) p l r with o|o <;> exact build _ _ _ _ (by decide) (by decide) (by decide) o

/-- Full saturation precludes either rim neighbour of the terminal port
from being the other endpoint. -/
theorem saturated_neighbours_internal (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 0)) (used : ∀i, Uses p (B.f i) (g.mate (B.f i))) :
    ¬IsEnd p (B.f 1) ∧ ¬IsEnd p (B.f 4) := by
  have inj {i j : Fin 5} (h : i≠j) : B.f i≠B.f j := fun eqv => h (B.f.injective eqv)
  have no {i j : Fin 5} (tip : IsEnd p (B.f i)) (ed : Uses p (B.f j) (B.f i)) :=
    CubicTrap.PentagonFactor.impossible_end nd (B.external i j) (used i) (uses_symm ed) tip
  have force {i j t u : Fin 5} (head : p.head?=some (B.f t)) (ed : IsEnd p (B.f u))
      (it : i≠t) (iz : i≠0) (ord : (i-1=j ∧ i+1=u) ∨ (i-1=u ∧ i+1=j)) :
      Uses p (B.f i) (B.f j) := by
    apply (CubicTrap.PentagonFactor.forced_two (a:=B.f j) (b:=g.mate (B.f i)) nd (uses_mem (used i)) _ _).1
    · rintro (h|h)
      · exact inj it (Option.some.inj (h.symm.trans head))
      · exact inj iz (Option.some.inj (h.symm.trans last))
    · intro x ux
      rcases (B.adj i x).mp (uses_legal g.symm legal ux) with h|h|h
      · rcases ord with ⟨jj,_⟩|⟨uu,_⟩
        · exact .inl (jj ▸ h)
        · exact (no ed ((h.trans (congrArg B.f uu)) ▸ ux)).elim
      · rcases ord with ⟨_,uu⟩|⟨_,jj⟩
        · exact (no ed ((h.trans (congrArg B.f uu)) ▸ ux)).elim
        · exact .inl (jj ▸ h)
      · exact .inr h
  have fork {a b c : Fin 5} (ne : a≠b) (u : Uses p (B.f a) (B.f c)) (v : Uses p (B.f b) (B.f c)) :=
    (neighbors_of_two nd (inj ne) (uses_symm u) (uses_symm v) (used c)).elim (B.external c a) (B.external c b)
  have tip : IsEnd p (B.f 0) := .inr last
  constructor
  · intro one
    obtain head|ht := one
    · have s := force (i:=2) (j:=3) head (Or.inl head) (by decide) (by decide) (by decide)
      have t := force (i:=4) (j:=3) head tip (by decide) (by decide) (by decide)
      exact fork (by decide) s t
    · exact inj (by decide : (1:Fin 5)≠0) (Option.some.inj (ht.symm.trans last))
  · intro four
    obtain head|ht := four
    · have s := force (i:=3) (j:=2) head (Or.inl head) (by decide) (by decide) (by decide)
      have t := force (i:=1) (j:=2) head tip (by decide) (by decide) (by decide)
      exact fork (by decide) s t
    · exact inj (by decide : (4:Fin 5)≠0) (Option.some.inj (ht.symm.trans last))

theorem saturated_strands_of_last (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 0)) (used : ∀i, Uses p (B.f i) (g.mate (B.f i))) :
    ∃ (k a b c : Fin 5) (A X Y : List α), [k,a,b,c,0].Nodup ∧
      (a=k-1 ∨ a=k+1) ∧ (c=b-1 ∨ c=b+1) ∧ A.getLast?=some (B.f k) ∧
      p=A++excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f c) Y (B.f 0) := by
  obtain ⟨h1,h4⟩ := saturated_neighbours_internal g B nd legal last used
  exact saturated_strands g B nd legal last used h1 h4

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.saturated_strands
#print axioms CubicTrap.PentagonFactor.saturated_strands_of_last
