import PortLayout

namespace CubicTrap.PentagonFactor.TileCertificate

/-- Parametrize both three-mark runs using their first detour colours.
At each end of a run the free port can only be a rim neighbour of
the other used port. -/
theorem layout_is_encoded (l : Layout) (inj : Function.Injective l.visit)
    (par : ∀k,(l.visit k).val%2=0 ↔ k.val<3)
    (adj : ∀k,l.egress k=l.ingress k+1 ∨ l.egress k=l.ingress k-1)
    (equal : ∀k : Mark, k≠2 → k≠5 → l.egress k=l.ingress (k+1))
    (outside : ∀k : Mark,k≠2 → k≠5 → l.egress k=2 ∨ l.egress k=3) :
    ∃ev od s t a b c d,encode ev od s t a b c d=l := by
  obtain ⟨ev,od,labelsOk⟩ := labels_cover l.visit inj par
  have extract {x : Colour} (h : x=2 ∨ x=3) : ∃s,alt s=x := by
    rcases h with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have swap : ∀s x, (x=2 ∨ x=3) → (x=alt s+1 ∨ x=alt s-1) → alt (!s)=x := by decide
  have left : ∀x y : Colour, y=x+1 ∨ y=x-1 → ∃s,shift y s=x := by decide
  have right : ∀x y : Colour,y=x+1 ∨ y=x-1 → ∃s,shift x s=y := by decide
  have cross0 : l.egress 0=l.ingress 1 := equal 0 (by decide) (by decide)
  have cross1 : l.egress 1=l.ingress 2 := equal 1 (by decide) (by decide)
  have cross3 : l.egress 3=l.ingress 4 := equal 3 (by decide) (by decide)
  have cross4 : l.egress 4=l.ingress 5 := equal 4 (by decide) (by decide)
  obtain ⟨s,sx⟩ := extract (outside 0 (by decide) (by decide))
  obtain ⟨t,tx⟩ := extract (outside 3 (by decide) (by decide))
  have sy := swap s (l.egress 1) (outside 1 (by decide) (by decide)) (by rw [sx,cross0];exact adj 1)
  have ty := swap t (l.egress 4) (outside 4 (by decide) (by decide)) (by rw [tx,cross3];exact adj 4)
  obtain ⟨a,ha⟩ := left _ _ (adj 0)
  obtain ⟨b,hb⟩ := right _ _ (adj 2)
  obtain ⟨c,hc⟩ := left _ _ (adj 3)
  obtain ⟨d,hd⟩ := right _ _ (adj 5)
  refine ⟨ev,od,s,t,a,b,c,d,?_⟩
  have pass1 : (encode ev od s t a b c d).ingress=l.ingress := by
    funext k
    fin_cases k <;> first
      | exact ((congrArg (fun x=>shift x a) sx).trans ha)
      | exact sx.trans cross0
      | exact sy.trans cross1
      | exact ((congrArg (fun x=>shift x c) tx).trans hc)
      | exact tx.trans cross3
      | exact ty.trans cross4
  have pass2 : (encode ev od s t a b c d).egress=l.egress := by
    funext k
    fin_cases k <;> first
      | exact sx
      | exact sy
      | exact ((congrArg (fun x=>shift x b) (sy.trans cross1)).trans hb)
      | exact tx
      | exact ty
      | exact ((congrArg (fun x=>shift x d) (ty.trans cross4)).trans hd)
  cases l
  exact (Layout.mk.injEq ..).mpr ⟨labelsOk,pass1,pass2⟩

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.layout_is_encoded
