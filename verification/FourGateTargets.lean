import SaturatedGates
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

private theorem center (g : Frame α ι e) (u : α) : (frameRim g u).f 0=u := by
  simp [frameRim,CubicTrap.PentEscape.listing]

/-- The two rim neighbours of a vertex. -/
def RingNear (g : Frame α ι e) (x z : α) : Prop :=
  z=(frameRim g x).f 4 ∨ z=(frameRim g x).f 1

private theorem ring_iff (g : Frame α ι e) (x z : α) (other : z≠g.mate x) :
    e z x=true ↔ RingNear g x z := by
  have adj := (frameRim g x).adj 0 z
  rw [center] at adj
  change e x z=true ↔ z=(frameRim g x).f 4 ∨ z=(frameRim g x).f 1 ∨ z=g.mate x at adj
  exact ⟨fun h => by
    rcases adj.mp (g.symm _ _ h) with u|u|u
    · exact .inl u
    · exact .inr u
    · exact (other u).elim,
    fun h => g.symm _ _ (adj.mpr (h.imp_right Or.inl))⟩

/-- At a saturated endpoint, every neighbour of every port already belongs
to the arm. Endpoint changes confined to the rim cannot hit an exterior gate. -/
theorem saturated_closed_neighbourhood (g : Frame α ι e) (C : Rim e g.mate) {S : List α}
    (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) {t : Port} {z : α}
    (near : e (C.f t) z=true) : z∈S := by
  rcases (C.adj t z).mp near with rfl|rfl|rfl
  · exact uses_mem (sat _)
  · exact uses_mem (sat _)
  · exact uses_mem_right (sat _)

/-- In a simple normalized path the local three gates reduce, for an
exposed mate, to the four rim neighbours of the hole and outside pivot. -/
theorem mate_gate_iff_four (g : Frame α ι e) (B C : Rim e g.mate)
    (K S : List α) {h : α} (hole : g.mate (B.f 1)=h) (nd : ((K++farArc B)++S).Nodup)
    (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) (t : Port) :
    Gate B h (g.mate (C.f t)) ↔
      RingNear g h (g.mate (C.f t)) ∨ RingNear g (g.mate (B.f 3)) (g.mate (C.f t)) := by
  let z := g.mate (C.f t)
  have zm : z∈S := uses_mem_right (sat t)
  have cm : C.f t∈S := uses_mem (sat t)
  have notM (u) (h : u∈farArc B) : u∉S := (List.nodup_append.mp nd).2.2 (List.mem_append_right K h)
  have outside (i : Port) (inM : B.f i∈farArc B) : z≠B.f i := fun eq => notM _ inM (eq ▸ zm)
  have no0 : e z (B.f 0) ≠ true := by
    intro hit
    rcases (B.adj 0 _).mp (g.symm _ _ hit) with u|u|u
    · exact outside 4 (by simp [farArc]) u
    · exact outside 1 (by simp [farArc]) u
    · exact notM _ (show B.f 0∈farArc B by simp [farArc]) (g.invol.injective u ▸ cm)
  have rh := ring_iff g h z (by
    rw [←hole,g.invol]
    exact outside 1 (by simp [farArc]))
  have rd := ring_iff g (g.mate (B.f 3)) z (by
    rw [g.invol]
    exact outside 3 (by simp [farArc]))
  change e z h=true ∨ e z (B.f 0)=true ∨ e z (g.mate (B.f 3))=true ↔ _
  simp only [rh,rd,no0,Bool.false_eq_true,false_or,z]

theorem rim_cannot_hit (g : Frame α ι e) (B C : Rim e g.mate) (K S : List α) {h : α}
    (nd : ((K++farArc B)++S).Nodup) (abs : h∉S)
    (kl : K.getLast?=some (g.mate (B.f 3))) (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) (t : Port) :
    ¬Gate B h (C.f t) := by
  intro gate
  have dis := (List.nodup_append.mp nd).2.2
  have all := fun {z : α} (ed : e (C.f t) z=true) => saturated_closed_neighbourhood g C sat ed
  rcases gate with h|h|h
  · exact abs (all h)
  · exact dis (List.mem_append_right K (show B.f 0∈farArc B by simp [farArc])) (all h)
  · exact dis (List.mem_append_left _ (List.mem_of_getLast? kl)) (all h)

/-- If the four targets all fail, the direct three-gate strategy has no
other exposed port to try. If one of the four eligible mates hits either
target ring, completion uses only one exchange and at most three turns. -/
theorem four_target_repair (g : Frame α ι e) (B C : Rim e g.mate) (K S : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (leg : EdgeChain e ((K++farArc B)++S)) (abs : h∉S)
    (last : S.getLast?=some (C.f 0)) (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) :
    ∃ k a b c : Port, [k,a,b,c,0].Nodup ∧ HasPairing g C S k a b c 0 ∧ (∀t, ¬Gate B h (C.f t)) ∧
      (∀t, Gate B h (g.mate (C.f t)) ↔ RingNear g h (g.mate (C.f t)) ∨ RingNear g (g.mate (B.f 3)) (g.mate (C.f t))) ∧
      (∀t, exitMask k (a,b) (c,0) t=true →
        RingNear g h (g.mate (C.f t)) → GateFinish g ((K++farArc B)++S) h 1) ∧
      (∀t, exitMask k (a,b) (c,0) t=true →
        RingNear g (g.mate (B.f 3)) (g.mate (C.f t)) → GateFinish g ((K++farArc B)++S) h 3) := by
  obtain ⟨k,a,b,c,d,shape,_,out,_⟩ := saturated_exposures g C (List.nodup_append.mp nd).2.1
    (List.chain'_append.mp leg).2.1 last sat
  have eqv := mate_gate_iff_four g B C K S hole nd sat
  refine ⟨k,a,b,c,d,shape,rim_cannot_hit g B C K S nd abs kl sat,eqv,?_,?_⟩
  · intro t port hit
    have r := (frameRim g h).adj 0 (g.mate (C.f t))
    rw [center] at r
    apply mate_hole_one g B K S sh leg (out t port)
    exact g.symm _ _ (r.mpr (hit.imp_right Or.inl))
  · exact fun t ok near => mate_gate g B K S hole kl sh leg (out t ok) ((eqv t).mpr (.inr near))

private theorem ring_block (g : Frame α ι e) {x z : α} (near : RingNear g x z) : g.block z=g.block x := by
  rcases near with rfl|rfl <;>
    exact (CubicTrap.PentagonFactor.rim_blocks g _ _).trans (congrArg _ (center g x))

/-- Each of the two target rings singles out at most one candidate port
of a fixed saturated block whenever the quotient is simple. -/
theorem target_port_unique (g : Frame α ι e) (simple : g.simplePorts) (C : Rim e g.mate)
    {i j : Port} {x : α} (u : RingNear g x (g.mate (C.f i))) (v : RingNear g x (g.mate (C.f j))) : i=j :=
  C.f.injective (simple _ _ ((CubicTrap.PentagonFactor.rim_blocks g C i).trans
    (CubicTrap.PentagonFactor.rim_blocks g C j).symm) ((ring_block g u).trans (ring_block g v).symm))

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.four_target_repair
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.target_port_unique
