import PortPivots
import PortLayoutCover

namespace CubicTrap.PentagonFactor.TileCertificate
open Posa PosaExchange PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- A phase witness and the four normalized port colours determine an
actual sequence of right rotations exposing a forbidden endpoint.
Corridors are arbitrary physical vertex sequences. -/
theorem physical_port_escape (l : Layout) (inj : Function.Injective l.visit)
    (par : ∀k,(l.visit k).val%2=0 ↔ k.val<3)
    (adj : ∀k,l.egress k=l.ingress k+1 ∨ l.egress k=l.ingress k-1)
    (equal : ∀k : Mark,k≠2 → k≠5 → l.egress k=l.ingress (k+1))
    (outside : ∀k : Mark,k≠2 → k≠5 → l.egress k=2 ∨ l.egress k=3)
    (valid : passes l=true)
    (word : Nat → List α) (site : Nat → α) (single : ∀j,j<30 → word j=[site j])
    (legal : ∀u v,chord u v=true → e (site u) (site v)=true) :
    ∃Q z, Rooted e (expand word (initial l)) Q ∧ Q.getLast?=some (site z) ∧ terminal l z=true := by
  obtain ⟨ev,od,s,t,a,b,c,d,form⟩ := layout_is_encoded l inj par adj equal outside
  obtain ⟨seq,ok⟩ := encoded_exit_script ev od s t a b c d (form.symm ▸ valid)
  exact accepted_exit (form ▸ ok) word site single e legal

/-- The actual tip is either the hole-facing site of the shield, or
the unique ordinary site with none of the four named matching colours. -/
theorem terminal_cases (l : Layout) {z : Nat} (tip : terminal l z=true) : z<30 ∧
    ((decodeMark z=0 ∧ decodeColour z=0) ∨
      ∃k,decodeMark z=l.visit k ∧ l.visit k≠0 ∧ decodeColour z≠colour (l.visit k) ∧
        decodeColour z≠colour (l.visit k-1) ∧ decodeColour z≠l.ingress k ∧ decodeColour z≠l.egress k) := by
  have small : z<30 := by
    by_contra! large
    simp [terminal,large] at tip
  refine ⟨small,?_⟩
  by_cases zero : decodeMark z=0
  · exact Or.inl ⟨zero,by simpa [terminal,small,zero] using tip⟩
  · right
    simp [terminal,small,zero] at tip
    obtain ⟨k,⟨⟨⟨⟨h,one⟩,two⟩,three⟩,four⟩⟩ := tip
    exact ⟨k,h,fun fail=>zero (h.trans fail),one,two,three,four⟩

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.physical_port_escape
