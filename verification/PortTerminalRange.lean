import PortRepairCells

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

private theorem departing_not_last {P : List Nat} {x y d : Nat} (nd : P.Nodup)
    (last : P.getLast?=some d) (edge : Follows P x y) : x≠d := by
  induction P with
  | nil => simp [Follows] at edge
  | cons a S ih =>
    cases S with
    | nil => simp [Follows] at edge
    | cons b T =>
      have tl : (b::T).getLast?=some d := by simpa using last
      rcases (show (x=a ∧ y=b) ∨ Follows (b::T) x y by simpa [Follows,and_comm] using edge) with ⟨rfl,rfl⟩|next
      · intro eqv
        exact (List.nodup_cons.mp nd).1 (eqv ▸ List.mem_of_getLast? tl)
      · exact ih (List.nodup_cons.mp nd).2 tl next

theorem terminal_range {r k d : Nat} {P : List Nat} (ph : Physical r k 5 P)
    (last : P.getLast?=some d) : (4<d ∧ d<110 ∧ d≠hole r k) := by
  obtain ⟨y,ny⟩:=ph.departs4
  have n4:=departing_not_last ph.nodup last ny
  have n3:=departing_not_last ph.nodup last ph.strip34
  have n2:=departing_not_last ph.nodup last ph.strip23
  have n1:=departing_not_last ph.nodup last ph.strip12
  have n0 : 0≠d := by
    obtain ⟨T,form⟩:=List.head?_eq_some_iff.mp ph.head
    cases T with
    | nil => have size:=ph.size; simp [form] at size
    | cons a B =>
      apply departing_not_last ph.nodup last (y:=a)
      rw [form]
      simp [Follows]
  exact ⟨by omega,(ph.span _).mp (List.mem_of_getLast? last)⟩

theorem restricted_cells_suffice (fuel : Nat)
    (done_ : ∀r∈[3,4,5,9],∀k∈[0,4],∀d : Fin 110,4<d.val → d.val≠hole r k → allCellCheck r k d.val fuel=true) :
    AllAdverse.AllCells := by
  intro r k P d hr hk ph last small
  have conditions:=terminal_range ph last
  refine ⟨fuel,check_covers_every_order hr ph last ?_⟩
  exact done_ r hr k (by rcases hk with rfl|rfl <;> simp) ⟨d,small⟩ conditions.1 conditions.2.2

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.restricted_cells_suffice
