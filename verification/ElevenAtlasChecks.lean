import ElevenAtlasCertificates

namespace CubicTrap.HaarPentagon.ElevenAtlas

set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

private theorem ifRows {p : Prop} [Decidable p] {A B : List (Nat × Nat)}
    {f : Nat × Nat → Bool} (yes : p → A.all f=true)
    (no : ¬p → B.all f=true) : (if p then A else B).all f=true := by
  by_cases h : p
  · simpa only [if_pos h] using yes h
  · simpa only [if_neg h] using no h

/-- Every listed path has a physical rotation trace exposing a neighbour of its hole. -/
theorem atlas_checked (r k c : Nat) (row : Nat × Nat) (mem : row∈atlas r k c) : checks r k row=true := by
  suffices ok : (atlas r k c).all (checks r k)=true from List.all_eq_true.mp ok _ mem
  unfold atlas
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked300
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked341
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked342
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked343
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked400
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked441
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked442
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked443
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked500
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked541
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked542
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked543
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked900
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked941
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked942
  intro _
  apply ifRows
  · rintro ⟨rfl,rfl,rfl⟩
    exact checked943
  intro _
  rfl

/-- A listed oriented path exposes a hole neighbour by at most eight double-ended rotations. -/
theorem listed_path_exposes {r k c : Nat} {P : List (Vertex 11)} (len : P.length≤109)
    (mem : ∃row∈atlas r k c, row.1=pack (P.map OriginalContact110.lab)) :
    ∃m≤8, ∃Q z,Alternating.Rotations (adj (r : ZMod 11)) m P Q ∧
      Alternating.IsEnd Q z ∧ adj (r : ZMod 11) z (atlasHole (r : ZMod 11) k)=true := by
  obtain ⟨row,hit,key⟩ := mem
  exact checked_row len row key (atlas_checked r k c row hit)

end CubicTrap.HaarPentagon.ElevenAtlas
#print axioms CubicTrap.HaarPentagon.ElevenAtlas.atlas_checked
