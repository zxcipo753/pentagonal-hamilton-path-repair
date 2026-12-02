import Sharp
import CorridorHole
import OrbitLocalization

namespace CubicTrap.TwoExchange
open Posa

abbrev modulus (t : ℕ) := 12*t+26
instance (t : ℕ) : NeZero (modulus t) := ⟨by unfold modulus; omega⟩

private abbrev roomSet := sharpRooms true
private abbrev full := sharpRoom true
private abbrev otherSet (t : ℕ) := roomSet.map (List.map (twist t))

def seed (t : ℕ) := full.reverse ++ middle t ++ full.map (twist t)
def witness (t : ℕ) := (seed t).map (reduce (modulus t))
def holeInStrip (t : ℕ) : V 0 := ((show ℤ from -6*(t:ℤ)-5),4)
def hole (t : ℕ) := reduce (modulus t) (holeInStrip t)

private theorem ownBounds {p x} (hp : p ∈ roomSet) (hx : x ∈ p) :
    0 ≤ height x ∧ height x ≤ 9 := sharp_bounds true p hp x hx

private theorem otherBounds {t : ℕ} {p x} (hp : p ∈ otherSet t) (hx : x ∈ p) :
    -12*(t:ℤ)-16 ≤ height x ∧ height x ≤ -12*(t:ℤ)-7 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have := ownBounds hu hy
  rw [height_twist]
  omega

private theorem otherMem (t : ℕ) : full.map (twist t) ∈ otherSet t :=
  List.mem_map_of_mem (f := List.map (twist t)) (sharp_mem true)

private theorem otherClosed (t : ℕ) :
    ∀ p ∈ otherSet t, ∀ q ∈ rightMoves adj p, q ∈ otherSet t :=
  transport_closed adj adj (twist t) _ (sharp_closed true)
    (fun _ _ x _ y _ => (twist_adj t x y).symm)

private theorem otherSealed (t : ℕ) : ∀ p ∈ otherSet t, Sealed adj p := by
  apply transport_sealed adj adj (twist t) _ (sharp_sealed true)
  intro x z h
  obtain ⟨y,rfl⟩ := twist_surj t z
  exact ⟨y,(twist_adj _ _ _).symm.trans h,rfl⟩

private theorem apart {t a b x} (ha : a ∈ roomSet) (hb : b ∈ otherSet t) (hx : x ∈ a) : x ∉ b := by
  intro h
  have := ownBounds ha hx
  have := otherBounds hb h
  omega

private theorem apartLeft {t a x} (hx : x ∈ middle t) (ha : a ∈ roomSet) : x ∉ a := by
  intro h
  have := middle_bounds hx
  have := ownBounds ha h
  omega

private theorem apartRight {t b x} (hx : x ∈ middle t) (hb : b ∈ otherSet t) : x ∉ b := by
  intro h
  have := middle_bounds hx
  have := otherBounds hb h
  omega

private theorem seed_trap (t : ℕ) : Trapped adj (seed t) :=
  join_trapped adj roomSet (otherSet t) (middle t) (sharp_nonempty true)
    (transport_nonempty _ _ (sharp_nonempty true)) (sharp_closed true) (otherClosed t)
    (sharp_sealed true) (otherSealed t) (fun _ ha _ hb _ h => apart ha hb h)
    (fun _ hx _ ha => apartLeft hx ha) (fun _ hx _ hb => apartRight hx hb)
    (sharp_mem true) (otherMem t)

private theorem seed_rep {t q} (hr : Reach adj (seed t) q) :
    ∃ a ∈ roomSet, ∃ b ∈ otherSet t, q = a.reverse ++ middle t ++ b :=
  join_localize adj roomSet (otherSet t) (middle t) (sharp_nonempty true)
    (transport_nonempty _ _ (sharp_nonempty true)) (sharp_closed true) (otherClosed t)
    (sharp_sealed true) (otherSealed t) (fun _ ha _ hb _ h => apart ha hb h)
    (fun _ hx _ ha => apartLeft hx ha) (fun _ hx _ hb => apartRight hx hb)
    (sharp_mem true) (otherMem t) q hr

private theorem seed_nodup (t : ℕ) : (seed t).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, (sharp_nodup true).map (twist_inj t), ?_⟩
  · exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr (sharp_nodup true), middle_nodup t,
      fun x hx hm => apartLeft hm (sharp_mem true) (List.mem_reverse.mp hx)⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact apart (sharp_mem true) (otherMem t) (List.mem_reverse.mp h)
    · exact apartRight h (otherMem t)

private theorem seed_chain (t : ℕ) : (seed t).Chain' (fun x y => adj x y = true) := by
  have hl : full.reverse.Chain' (fun x y => adj x y = true) :=
    List.chain'_reverse.mpr ((sharp_chain true).imp (fun _ _ h => adj_symm h))
  have hr : (full.map (twist t)).Chain' (fun x y => adj x y = true) :=
    List.chain'_map_of_chain' _ (fun x y (h : adj x y = true) => (twist_adj t x y).trans h) (sharp_chain true)
  obtain ⟨a,ha⟩ := List.head?_eq_some_iff.mp (sharp_head true)
  change full = (0,0) :: a at ha
  rw [ha,List.reverse_cons] at hl
  rw [ha,List.map_cons] at hr
  simpa [seed,ha] using stitch hl (middle_chain t) hr

private theorem seed_bounds {t x} (hx : x ∈ seed t) :
    -12*(t:ℤ)-16 ≤ height x ∧ height x ≤ 9 := by
  rcases List.mem_append.mp hx with h|h
  · rcases List.mem_append.mp h with h|h
    · have := ownBounds (sharp_mem true) (List.mem_reverse.mp h); omega
    · have := middle_bounds h; omega
  · have := otherBounds (otherMem t) h; omega

private theorem seed_inj (t : ℕ) :
    ∀ x ∈ seed t, ∀ y ∈ seed t, reduce (modulus t) x = reduce (modulus t) y → x = y := by
  intro x hx y hy h
  have := seed_bounds hx
  have := seed_bounds hy
  apply band_inj (-12*(t:ℤ)-16) _ _ h <;> unfold modulus <;> push_cast <;> omega

private theorem hole_out (t : ℕ) : hole t ∉ witness t := by
  intro h
  obtain ⟨x,hx,hh⟩ := List.mem_map.mp h
  have hb := seed_bounds hx
  have he : x = holeInStrip t := by
    apply band_inj (-12*(t:ℤ)-16) _ _ hh
    · unfold modulus; push_cast; omega
    · change _ ≤ -6*(t:ℤ)-5 ∧ -6*(t:ℤ)-5 < _; unfold modulus; push_cast; omega
  subst x
  have hhgt : height (holeInStrip t) = -6*(t:ℤ)-5 := rfl
  rcases List.mem_append.mp hx with h|h
  · rcases List.mem_append.mp h with h|h
    · have := ownBounds (sharp_mem true) (List.mem_reverse.mp h); omega
    · exact middle_missing t h
  · have := otherBounds (otherMem t) h; omega

theorem strip_witness (t : ℕ) : (witness t).Nodup ∧
    (witness t).Chain' (fun x y => adj x y = true) ∧ (∀ x, x ∈ witness t ↔ x ≠ hole t) := by
  have hn : (witness t).Nodup := (seed_nodup t).map_on (seed_inj t)
  have hl : (witness t).length+1 = 6*modulus t := by
    simp [witness,seed,sharp_length,middle_length,modulus]; omega
  refine ⟨hn,List.chain'_map_of_chain' _ (fun _ _ h => reduce_adj _ h) (seed_chain t),?_⟩
  have comp : ((witness t).toFinset)ᶜ = {hole t} := by
    have hc : ((witness t).toFinset)ᶜ.card = 1 := by
      rw [Finset.card_compl,List.toFinset_card_of_nodup hn]
      have he : Fintype.card (V (modulus t)) = 6*modulus t := by simp [V,Nat.mul_comm]
      omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
    have hh : hole t ∈ ((witness t).toFinset)ᶜ := by simpa using hole_out t
    rw [hv,Finset.mem_singleton] at hh
    simpa [hh] using hv
  intro x
  have : x ∉ witness t ↔ x = hole t := by
    simpa using (show x ∈ ((witness t).toFinset)ᶜ ↔ x ∈ ({hole t} : Finset _) by rw [comp])
  tauto

private theorem natval_left {t : ℕ} {x : V 0} (h : 0 ≤ height x ∧ height x ≤ 9) :
    (reduce (modulus t) x).1.val ≤ 19 := by
  have hmod := ZMod.val_intCast (n := modulus t) (height x)
  rw [Int.emod_eq_of_lt h.1 (by unfold modulus; push_cast; omega)] at hmod
  change ((height x : ZMod (modulus t))).val ≤ 19
  omega

private theorem natval_lift {t : ℕ} {x : V 0} (h : -(modulus t : ℤ) ≤ height x ∧ height x < 0) :
    ((reduce (modulus t) x).1.val : ℤ) = height x + modulus t := by
  have hmod := ZMod.val_intCast (n := modulus t) (height x)
  change (((height x : ZMod (modulus t))).val : ℤ) = height x + modulus t
  rw [hmod]
  have hz : (height x + modulus t) % modulus t = height x % modulus t := Int.add_emod_self ..
  rw [← hz, Int.emod_eq_of_lt (by omega) (by omega)]

theorem hole_val (t : ℕ) : (hole t).1.val = 6*t+21 := by
  have hh : height (holeInStrip t) = -6*(t:ℤ)-5 := rfl
  have ht := natval_lift (t := t) (x := holeInStrip t) (by rw [hh]; unfold modulus; push_cast; omega)
  rw [hh] at ht
  apply Int.ofNat_inj.mp
  calc
    _ = -6*(t:ℤ)-5 + modulus t := ht
    _ = _ := by unfold modulus; push_cast; ring

private theorem record_end {V : Type*} {x : V} (a m b : List V) (hb : b ≠ [])
    (hx : x ∈ (a ++ m ++ b).getLast?) : x ∈ b := by
  obtain (h|⟨l,z,rfl⟩) := List.eq_nil_or_concat b
  · exact (hb h).elim
  · simpa using (show x = z → x ∈ l.concat z by intro hz; simp [hz,List.concat_eq_append]) (by
      simpa [List.concat_eq_append,eq_comm] using hx : x=z)

theorem reachable_endpoints (t : ℕ) (q : List (V (modulus t))) (hr : Reach adj (witness t) q) :
    (∀ x ∈ q.head?, x.1.val ≤ 19) ∧ (∀ x ∈ q.getLast?, x.1.val ≤ 19) := by
  obtain ⟨s,hs,rfl⟩ := lift_reachable adj adj _ _ (seed_trap t) (seed_inj t)
    (fun _ _ h => reduce_adj _ h) (local_onto _) q hr
  obtain ⟨a,ha,b,hb,rfl⟩ := seed_rep hs
  constructor
  · intro x hx
    rw [List.head?_map] at hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    have hr : y ∈ (b.reverse ++ (middle t).reverse ++ a).getLast? := by
      simpa [←List.getLast?_reverse] using hy
    have hm := record_end _ _ _ (sharp_nonempty true _ ha) hr
    exact natval_left (ownBounds ha hm)
  · intro x hx
    rw [List.getLast?_map] at hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    have hm := record_end _ _ _ (transport_nonempty _ _ (sharp_nonempty true) _ hb) hy
    have bound := otherBounds hb hm
    have eq := natval_lift (t := t) (x := y) (by unfold modulus; push_cast; omega)
    unfold modulus at eq ⊢
    push_cast at eq
    omega

end CubicTrap.TwoExchange
