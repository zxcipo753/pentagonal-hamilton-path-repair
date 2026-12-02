import LostPort
import OpenPentagon
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.extract_chunk from PentIsolated
open private CubicTrap.PentEscape.Next CubicTrap.PentEscape.next_cons from PentEscape
open private CubicTrap.Alternating.first_uses from LadderDegree
open private CubicTrap.PentagonFactor.used_oriented CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}
private theorem strands_except_head (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    {k a b c d : Fin 5} (neq : [k,a,b,c,d].Nodup)
    (nd : p.Nodup) (last : p.getLast?=some (B.f d))
    (used : ∀i,i≠k → Uses p (B.f i) (g.mate (B.f i)))
    (ord : ∃s t : List α,p=B.f k::B.f a::(s++B.f b::B.f c::t)) :
    ∃ X Y, p=[B.f k]++excursion g.mate (B.f a) X (B.f b)++
      excursion g.mate (B.f c) Y (B.f d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at neq
  let l : List α := []
  obtain ⟨s,t,form⟩ := ord
  change p=l++B.f k::B.f a::(s++B.f b::B.f c::t) at form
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
    (f₁ ▸ used a (by tauto)) (f₁ ▸ used b (by tauto)) (by simpa [A] using (B.external a k).symm)
    (by simpa [R] using (B.external b c).symm) (B.external a b) (diff (by tauto))
  obtain ⟨Y,hy⟩ := CubicTrap.PentagonFactor.extract_chunk (A++L) u [] (B.f c) (B.f d) (f₂ ▸ nd)
    (f₂ ▸ used c (by tauto)) (f₂ ▸ used d (by tauto)) (by
      have hh : A++L = (A++B.f a::s)++[B.f b] := by simp [L]
      rw [hh,List.getLast?_append_of_ne_nil _ (by simp)]
      exact fun bad => B.external c b (Option.some.inj bad).symm) (by simp)
    (B.external c d) (diff (by tauto))
  refine ⟨X,Y,?_⟩
  change p=A++_++_
  rw [←hx,←hy]
  simpa [L] using f₂

theorem open_pentagon_shape (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {k : Port}
    (nd : P.Nodup) (hd : P.head?=some (B.f k)) (last : P.getLast?=some (B.f 0))
    (one : Uses P (B.f 1) (B.f 2)) (four : Uses P (B.f 4) (B.f 3))
    (used : ∀i,i≠k → Uses P (B.f i) (g.mate (B.f i))) :
    ∃ a b c : Port, ∃ X Y : List α, [k,a,b,c,0].Nodup ∧ legal k (a,b) (c,0)=true ∧
      P=path B [B.f k] ⟨(a,b),X⟩ ⟨(c,0),Y⟩ := by
  have neq : k≠0 := by
    have sz : 2≤P.length := by
      cases P with
      | nil => simp at hd
      | cons x t => cases t with
        | nil => simp [Uses,edges] at one
        | cons w l => simp
    exact fun eqv => CubicTrap.PentagonFactor.ends_separate nd sz hd last (congrArg _ eqv)
  have build {a b c : Port} (distinct : [k,a,b,c,0].Nodup) (ok : legal k (a,b) (c,0)=true)
      (join1 : Uses P (B.f k) (B.f a)) (join2 : CubicTrap.PentEscape.Next P (B.f b) (B.f c)) :
      ∃ X Y : List α, [k,a,b,c,0].Nodup ∧ legal k (a,b) (c,0)=true ∧
        P=path B [B.f k] ⟨(a,b),X⟩ ⟨(c,0),Y⟩ := by
    obtain ⟨T,form⟩ := List.head?_eq_some_iff.mp hd
    have hh := (CubicTrap.Alternating.first_uses (List.nodup_cons.mp (form ▸ nd)).1).mp (form ▸ join1)
    obtain ⟨U,unf⟩ := List.head?_eq_some_iff.mp hh
    rw [unf] at form
    have diff := distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at diff
    rw [form] at join2
    have n1 := ((CubicTrap.PentEscape.next_cons ..).mp join2).resolve_left (fun h => (show k≠b by tauto) (B.f.injective h.1))
    have n2 := ((CubicTrap.PentEscape.next_cons ..).mp n1).resolve_left (fun h => (show a≠b by tauto) (B.f.injective h.1))
    obtain ⟨s,t,ord⟩ := n2
    obtain ⟨X,Y,sp⟩ := strands_except_head g B distinct nd last used ⟨s,t,by simpa only [ord] using form⟩
    exact ⟨X,Y,distinct,ok,sp⟩
  fin_cases k
  · exact (neq rfl).elim
  · rcases CubicTrap.PentagonFactor.used_oriented four with p|q
    · exact ⟨2,4,3,build (by decide) (by decide) one p⟩
    · exact ⟨2,3,4,build (by decide) (by decide) one q⟩
  · rcases CubicTrap.PentagonFactor.used_oriented four with p|q
    · exact ⟨1,4,3,build (by decide) (by decide) (uses_symm one) p⟩
    · exact ⟨1,3,4,build (by decide) (by decide) (uses_symm one) q⟩
  · rcases CubicTrap.PentagonFactor.used_oriented one with p|q
    · exact ⟨4,1,2,build (by decide) (by decide) (uses_symm four) p⟩
    · exact ⟨4,2,1,build (by decide) (by decide) (uses_symm four) q⟩
  · rcases CubicTrap.PentagonFactor.used_oriented one with p|q
    · exact ⟨3,1,2,build (by decide) (by decide) four p⟩
    · exact ⟨3,2,1,build (by decide) (by decide) four q⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.open_pentagon_shape
