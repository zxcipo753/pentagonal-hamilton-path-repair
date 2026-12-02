import DenseRimFast
import DenseElevenRows

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlas ElevenAtlasCoverage

private def finishWalk (r hh e d x : Nat) (back : List Nat) : Bool :=
  let p := (x::back).reverse
  x != d || !(p.zip p.tail).contains (1,2) ||
    !(p.zip p.tail).contains (2,3) || !(p.zip p.tail).contains (3,4) ||
    (rows r hh e).any fun row => row.1==pack p

/-- The search starts at the root and extends only across locally admissible
edges; the reversed prefix prevents vertex repetitions. -/
private def walk (r hh e d : Nat) (next : Nat→List Nat) :
    Nat → Nat → List Nat → Bool
  | 0,x,back => finishWalk r hh e d x back
  | n+1,x,back => (next x).all fun y =>
      back.contains y || walk r hh e d next n y (x::back)

private def plausible (r hh d absent : Nat) : Bool :=
  (List.range 22).all fun b => testRims r hh d absent b (fun _=>true)

private def choices (r hh d absent x : Nat) :=
  (nbhd r x).filter (fun y => fastAllowed r hh d absent x y)

def denseWalkCheck (r hh e absent d : Nat) : Bool :=
  !plausible r hh d absent || walk r hh e d (choices r hh d absent) 108 0 []

private theorem walk_valid (r hh e d : Nat) {P : List Nat} (p : Physical r hh 5 P)
    (last : P.getLast?=some d) (next : Nat→List Nat)
    (cover : ∀{a b},Follows P a b → b∈next a) (back : List Nat) (x : Nat) (tail : List Nat)
    (shape : P=back.reverse++x::tail)
    (ok : walk r hh e d next tail.length x back=true) : ∃code,(pack P,code)∈rows r hh e := by
  induction tail generalizing x back with
  | nil =>
    have eqv : (x::back).reverse=P := by simp [shape]
    have atEnd : x=d := by simpa [shape] using last
    have h1 : ((P.zip P.tail).contains (1,2))=true := by simpa only [List.contains_iff_mem] using p.strip12
    have h2 : ((P.zip P.tail).contains (2,3))=true := by simpa only [List.contains_iff_mem] using p.strip23
    have h3 : ((P.zip P.tail).contains (3,4))=true := by simpa only [List.contains_iff_mem] using p.strip34
    have check : (rows r hh e).any (fun row => row.1==pack P)=true := by
      simp only [List.length_nil,walk,finishWalk,eqv,h1,h2,h3] at ok
      simpa [atEnd] using ok
    obtain ⟨⟨k,c⟩,mem,key⟩ := List.any_eq_true.mp check
    have eqK : k=pack P := by simpa using key
    exact ⟨c,eqK ▸ mem⟩
  | cons y t ih =>
    have inside : Follows P x y := shape ▸ follows_strip
    have step := List.all_eq_true.mp ok y (cover inside)
    have fresh : y∉back := by
      intro inn
      have nd := shape ▸ p.nodup
      exact (List.nodup_append.mp nd).2.2 (List.mem_reverse.mpr inn) (by simp)
    have sub : walk r hh e d next t.length y (x::back)=true := by
      simpa [List.contains_iff_mem,fresh] using step
    exact ih (x::back) y (by simp [shape]) sub

theorem denseWalkCheck_sound {r hh e absent d : Nat} {P : List Nat} (p : Physical r hh 5 P)
    (last : P.getLast?=some d)
    (feas : ∀b,b<22 → ∃w,w<32 ∧ rimOK r hh d absent b w=true)
    (law : ∀{x y},Follows P x y → allowed r hh d absent x y=true)
    (ok : denseWalkCheck r hh e absent d=true) : ∃code,(pack P,code)∈rows r hh e := by
  have all : plausible r hh d absent=true := by
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨w,small,good⟩ := feas _ (List.mem_range.mp hb)
    exact testRims_of_word small good rfl
  obtain ⟨T,form⟩ := List.head?_eq_some_iff.mp p.head
  have len : T.length=108 := by have size := p.size; rw [form] at size; simp at size; omega
  have cover {x y : Nat} (pair : Follows P x y) : y∈choices r hh d absent x :=
    List.mem_filter.mpr ⟨p.legal _ _ pair,fastAllowed_of_allowed (law pair)⟩
  apply walk_valid r hh e d p last (choices r hh d absent) (fun h=>cover h) [] 0 T (by simpa using form)
  simpa [denseWalkCheck,all,len] using ok

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.denseWalkCheck_sound
