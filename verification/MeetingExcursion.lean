import MeetingRoutes
namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair RootMoves
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.MeetingRoutes.solves_rev from MeetingRoutes
def departing (s : Layout Bool) (t : Port) : Bool :=
  s.u && !s.v && s.w && !s.x && (t==s.a) && near s.a s.d && near s.z s.c && near s.b s.a

private theorem swing {α : Type} {e : α → α → Bool} (A : List α) (x : α) (B : List α)
    {tip : α} (last : (A++x::B).getLast?=some tip) (adj : e tip x=true) :
    A++x::B.reverse∈rightMoves e (A++x::B) := by
  rw [rightMoves,last]
  exact turnsFrom_iff.mpr ⟨A,x,B,rfl,adj,rfl⟩

theorem three_swings {α : Type} {e : α → α → Bool} (f : Port → α) (m : α → α)
    (live : ∀i j, near i j=true → e (f i) (f j)=true) (s : Layout (Gaps α)) (t : Port)
    (ok : departing (mask s) t=true) : Solves e f (m (f t)) (expr f m s) 3 := by
  rcases s with ⟨a,b,c,d,z,u,v,w,x⟩
  simp only [departing,mask,Layout.map,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hx⟩,ht⟩,ad⟩,zc⟩,ba⟩ := ok
  subst a
  cases v <;> simp at hv
  cases x <;> simp at hx
  obtain ⟨U,rfl⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨W,rfl⟩ := Option.isSome_iff_exists.mp hw
  let P := [f t,m (f t)]++U++[m (f b),f b,f c,m (f c)]++W++[m (f d),f d,f z]
  let Q := [m (f d)]++W.reverse++[m (f c),f c,f b,m (f b)]++U.reverse++[m (f t),f t,f d,f z]
  let R := [m (f d)]++W.reverse++[m (f c),f c,f z,f d,f t,m (f t)]++U++[m (f b),f b]
  let T := [m (f d)]++W.reverse++[m (f c),f c,f z,f d,f t,f b,m (f b)]++U.reverse++[m (f t)]
  have one : Q.reverse ∈ rightMoves e P.reverse := by
    let L := [f z]
    let S := [m (f d)]++W.reverse++[m (f c),f c,f b,m (f b)]++U.reverse++[m (f t),f t]
    have last : (L++ f d::S).getLast?=some (f t) := by simp [L,S,List.append_assoc,List.getLast?_append,List.getLast?_cons]
    simpa [P,Q,L,S,List.reverse_append,List.append_assoc] using swing L (f d) S last (live _ _ ad)
  have two : R∈rightMoves e Q := by
    let L := [m (f d)]++W.reverse++[m (f c)]
    let S := [f b,m (f b)]++U.reverse++[m (f t),f t,f d,f z]
    have last : (L++ f c::S).getLast?=some (f z) := by simp [L,S,List.append_assoc,List.getLast?_append,List.getLast?_cons]
    simpa [R,Q,L,S,List.reverse_append,List.append_assoc] using swing L (f c) S last (live _ _ zc)
  have three : T∈rightMoves e R := by
    let L := [m (f d)]++W.reverse++[m (f c),f c,f z,f d]
    let S := [m (f t)]++U++[m (f b),f b]
    have last : (L++ f t::S).getLast?=some (f b) := by simp [L,S,List.append_assoc,List.getLast?_append,List.getLast?_cons]
    simpa [R,T,L,S,List.reverse_append,List.append_assoc] using swing L (f t) S last (live _ _ ba)
  have start : Rotations e 1 P Q := by simpa using Rotations.left Rotations.start one
  refine ⟨3,by decide,T,?_,.inl (.inr ?_)⟩
  · simpa [P,expr,List.append_assoc] using Rotations.right (Rotations.right start two) three
  · simp [T,List.append_assoc,List.getLast?_append,List.getLast?_cons]

end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.three_swings
