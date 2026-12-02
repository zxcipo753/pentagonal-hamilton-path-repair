import PentTwoPorts
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CubicTrap.PentagonFactor
open scoped BigOperators
variable {α ι : Type} {e : α → α → Bool}

/-- The underlying simple quotient under contraction of the specified pentagons. -/
def Frame.quotientGraph (g : Frame α ι e) : SimpleGraph ι where
  Adj i j := ∃ u, g.block u = i ∧ g.block (g.mate u) = j
  symm := by
    rintro i j ⟨u,rfl,rfl⟩
    exact ⟨g.mate u,rfl,by rw [g.invol]⟩
  loopless := by rintro i ⟨u,hu,hm⟩; exact g.outside u (hm.trans hu.symm)

/-- Each pair of quotient blocks shares at most one matching edge. -/
def Frame.simplePorts (g : Frame α ι e) := ∀ u v,
  g.block u = g.block v → g.block (g.mate u) = g.block (g.mate v) → u=v

/-- Blocks containing the moving end of at least one right-rotation ordering. -/
def Frame.tipBlocks (g : Frame α ι e) (p : List α) : Set ι :=
  {i | ∃ q z, Rooted e p q ∧ q.getLast? = some z ∧ g.block z = i}

private theorem reaches_other (g : Frame α ι e) {p q b u}
    (reachable : Rooted e p q) (dep : Departure g q b u) :
    g.block (g.mate u) ∈ g.tipBlocks p := by
  obtain ⟨_,r,hr,tail⟩ := dep
  cases hz : r.getLast? with
  | none => simp [hz] at tail
  | some z =>
    exact ⟨r,z,reachable.trans hr,hz,by simpa [hz] using tail⟩

/-- Two accessible ports at each ordering give degree at least two in the
quotient graph induced by all reachable active-end blocks. -/
theorem two_neighbors_of_departures (g : Frame α ι e) {p : List α}
    (simple : g.simplePorts) (escape : ∀ q z, Rooted e p q → q.getLast? = some z →
      ∃ u v, u ≠ v ∧ Departure g q (g.block z) u ∧ Departure g q (g.block z) v)
    (i : g.tipBlocks p) : ∃ j k, j ≠ k ∧
      ((g.quotientGraph).induce (g.tipBlocks p)).Adj i j ∧
      ((g.quotientGraph).induce (g.tipBlocks p)).Adj i k := by
  obtain ⟨q,z,reach,hz,hi⟩ := i.property
  obtain ⟨u,v,ne,a,b⟩ := escape q z reach hz
  let j : g.tipBlocks p := ⟨_,reaches_other g reach a⟩
  let k : g.tipBlocks p := ⟨_,reaches_other g reach b⟩
  refine ⟨j,k,?_,⟨u,a.1.trans hi,rfl⟩,⟨v,b.1.trans hi,rfl⟩⟩
  intro eqv
  exact ne (simple u v (a.1.trans b.1.symm) (congrArg Subtype.val eqv))

/-- The handshaking identity forces a cycle in any finite nonempty graph
with two distinct neighbours at each vertex. -/
private theorem cycle_from_neighbors {V : Type} [Finite V] (G : SimpleGraph V)
    (v₀ : V) (neighbors : ∀ i, ∃ j k, j ≠ k ∧ G.Adj i j ∧ G.Adj i k) :
    ∃ v, ∃ w : G.Walk v v, w.IsCycle := by
  classical
  let c := G.connectedComponentMk v₀
  let H := G.induce c.supp
  letI := Fintype.ofFinite c.supp
  have lower (w : c.supp) : 2 ≤ H.degree w := by
    obtain ⟨j,k,jk,ja,ka⟩ := neighbors w
    let j' : c.supp := ⟨j,(c.mem_supp_congr_adj ja).mp w.property⟩
    let k' : c.supp := ⟨k,(c.mem_supp_congr_adj ka).mp w.property⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.one_lt_card_iff.mpr
    exact ⟨j',k',(H.mem_neighborFinset ..).mpr ja,(H.mem_neighborFinset ..).mpr ka,
      fun eqv => jk (congrArg Subtype.val eqv)⟩
  by_contra none
  have tree : H.IsTree := by
    refine ⟨c.connected_induce_supp,?_⟩
    intro w t ht
    have emb : H ↪g G := SimpleGraph.Embedding.induce c.supp
    exact none ⟨_,t.map emb.toHom,ht.map emb.injective⟩
  have a := tree.card_edgeFinset
  have b := H.sum_degrees_eq_twice_card_edges
  have d := Finset.sum_le_sum (s := (Finset.univ : Finset c.supp)) (fun i _ => lower i)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at d
  omega

theorem cycle_of_departures [Finite ι] (g : Frame α ι e) {p : List α}
    (simple : g.simplePorts) (active : ∃ z, p.getLast? = some z)
    (escape : ∀ q z, Rooted e p q → q.getLast? = some z →
      ∃ u v, u ≠ v ∧ Departure g q (g.block z) u ∧ Departure g q (g.block z) v) :
    ∃ i, ∃ w : ((g.quotientGraph).induce (g.tipBlocks p)).Walk i i, w.IsCycle := by
  obtain ⟨z,hz⟩ := active
  exact cycle_from_neighbors _ ⟨_,p,z,.refl,hz,rfl⟩ (two_neighbors_of_departures g simple escape)

/-- The quotient girth lower-bounds the number of distinct pentagons reached
by the moving endpoint. -/
theorem girth_le_blocks_of_departures [Finite ι] (g : Frame α ι e) {p : List α}
    (simple : g.simplePorts) (active : ∃ z, p.getLast? = some z)
    (escape : ∀ q z, Rooted e p q → q.getLast? = some z →
      ∃ u v, u ≠ v ∧ Departure g q (g.block z) u ∧ Departure g q (g.block z) v) :
    g.quotientGraph.girth ≤ Nat.card (g.tipBlocks p) := by
  classical
  letI := Fintype.ofFinite (g.tipBlocks p)
  obtain ⟨i,w,hw⟩ := cycle_of_departures g simple active escape
  let emb : g.quotientGraph.induce (g.tipBlocks p) ↪g g.quotientGraph :=
    SimpleGraph.Embedding.induce (g.tipBlocks p)
  have lower := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _ (w.map emb.toHom)
    (hw.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have natLower := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  have upper := hw.support_nodup.length_le_card
  simp only [List.length_tail, SimpleGraph.Walk.length_support,Nat.add_sub_cancel,Nat.card_eq_fintype_card] at *
  exact (show g.quotientGraph.girth ≤ w.length from natLower).trans upper

private theorem all_departures (g : Frame α ι e) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true)) (size : 2 ≤ p.length)
    (stuck : ¬ CanGrowRight e p) : ∀ q z, Rooted e p q → q.getLast? = some z →
      ∃ u v, u ≠ v ∧ Departure g q (g.block z) u ∧ Departure g q (g.block z) v := by
  intro q z reach last
  have perm := Posa.reach_perm reach.reach
  apply two_ports g (perm.nodup_iff.mpr nd) (PosaExchange.reach_path g.symm legal reach.reach) last
    (perm.length_eq ▸ size)
  rintro ⟨r,y,x,run,hr,fresh,edge⟩
  exact stuck ⟨r,y,x,reach.trans run,hr,fun hx => fresh (perm.mem_iff.mpr hx),edge⟩

/-- Every reachable moving-end block has two distinct reachable neighbours
when the fixed-root orbit cannot extend. -/
theorem blocked_neighbors (g : Frame α ι e) {p : List α} (simple : g.simplePorts)
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true)) (size : 2 ≤ p.length)
    (stuck : ¬ CanGrowRight e p) (i : g.tipBlocks p) :
    ∃ j k, j ≠ k ∧
      ((g.quotientGraph).induce (g.tipBlocks p)).Adj i j ∧
      ((g.quotientGraph).induce (g.tipBlocks p)).Adj i k :=
  two_neighbors_of_departures g simple (all_departures g nd legal size stuck) i

/-- On a finite simple quotient, a fixed-root rotation orbit either extends
or visits moving-end blocks containing a quotient cycle. -/
theorem extend_or_quotient_cycle [Finite ι] (g : Frame α ι e) {p : List α}
    (simple : g.simplePorts) (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y = true))
    (size : 2 ≤ p.length) : CanGrowRight e p ∨
      ((∃ i, ∃ w : ((g.quotientGraph).induce (g.tipBlocks p)).Walk i i, w.IsCycle) ∧
        g.quotientGraph.girth ≤ Nat.card (g.tipBlocks p)) := by
  classical
  by_cases growth : CanGrowRight e p
  · exact .inl growth
  have active : ∃ z, p.getLast? = some z := ⟨p.getLast (by rintro rfl; simp at size),List.getLast?_eq_getLast _⟩
  have escapes := all_departures g nd legal size growth
  exact .inr ⟨cycle_of_departures g simple active escapes,girth_le_blocks_of_departures g simple active escapes⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.blocked_neighbors
#print axioms CubicTrap.PentagonFactor.extend_or_quotient_cycle
