import PortLayout

namespace CubicTrap.PentagonFactor.TileCertificate

private def key (s t a b c d : Bool) : Nat :=
  s.toNat*32+t.toNat*16+a.toNat*8+b.toNat*4+c.toNat*2+d.toNat

private def picks0 : Nat → List Nat
  | 8 => [31,15]
  | 9 => [31,15]
  | 10 => [31,14,3]
  | 11 => [31,14,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid0 : ∀s t a b c d : Bool,
    passes (encode 0 0 s t a b c d)=true →
    (picks0 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 0 s t a b c d) (picks0 (key s t a b c d))=true := by decide +kernel

private def picks1 : Nat → List Nat
  | 8 => [31,15]
  | 10 => [31,14,3]
  | 25 => [31,16,13]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid1 : ∀s t a b c d : Bool,
    passes (encode 0 1 s t a b c d)=true →
    (picks1 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 1 s t a b c d) (picks1 (key s t a b c d))=true := by decide +kernel

private def picks2 : Nat → List Nat
  | 10 => [31,22,19]
  | 11 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid2 : ∀s t a b c d : Bool,
    passes (encode 0 2 s t a b c d)=true →
    (picks2 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 2 s t a b c d) (picks2 (key s t a b c d))=true := by decide +kernel

private def picks3 : Nat → List Nat
  | 10 => [31,26,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid3 : ∀s t a b c d : Bool,
    passes (encode 0 3 s t a b c d)=true →
    (picks3 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 3 s t a b c d) (picks3 (key s t a b c d))=true := by decide +kernel

private def picks4 : Nat → List Nat
  | 10 => [31,22,19]
  | 27 => [31,20,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid4 : ∀s t a b c d : Bool,
    passes (encode 0 4 s t a b c d)=true →
    (picks4 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 4 s t a b c d) (picks4 (key s t a b c d))=true := by decide +kernel

private def picks5 : Nat → List Nat
  | 10 => [31,26,3]
  | 26 => [31,27,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid5 : ∀s t a b c d : Bool,
    passes (encode 0 5 s t a b c d)=true →
    (picks5 (key s t a b c d)).length≤8 ∧
    accepts (encode 0 5 s t a b c d) (picks5 (key s t a b c d))=true := by decide +kernel

private def picks6 : Nat → List Nat
  | 8 => [31,15]
  | 9 => [31,15]
  | 10 => [31,14,9,15]
  | 11 => [31,14,9,15]
  | 12 => [31,15]
  | 13 => [31,15]
  | 14 => [31,14,10,7]
  | 15 => [31,14,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid6 : ∀s t a b c d : Bool,
    passes (encode 1 0 s t a b c d)=true →
    (picks6 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 0 s t a b c d) (picks6 (key s t a b c d))=true := by decide +kernel

private def picks7 : Nat → List Nat
  | 8 => [31,15]
  | 10 => [31,14,9,23,20,4,1]
  | 12 => [31,15]
  | 14 => [31,14,10,7]
  | 29 => [31,16,13]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid7 : ∀s t a b c d : Bool,
    passes (encode 1 1 s t a b c d)=true →
    (picks7 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 1 s t a b c d) (picks7 (key s t a b c d))=true := by decide +kernel

private def picks8 : Nat → List Nat
  | 10 => [31,22,19]
  | 11 => [31,22,19]
  | 14 => [31,22,19]
  | 15 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid8 : ∀s t a b c d : Bool,
    passes (encode 1 2 s t a b c d)=true →
    (picks8 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 2 s t a b c d) (picks8 (key s t a b c d))=true := by decide +kernel

private def picks9 : Nat → List Nat
  | 10 => [31,26,9,29]
  | 14 => [31,26,10,7]
  | 28 => [31,27,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid9 : ∀s t a b c d : Bool,
    passes (encode 1 3 s t a b c d)=true →
    (picks9 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 3 s t a b c d) (picks9 (key s t a b c d))=true := by decide +kernel

private def picks10 : Nat → List Nat
  | 10 => [31,22,19]
  | 14 => [31,22,19]
  | 25 => [31,20,9,15]
  | 27 => [31,20,9,15]
  | 29 => [31,20,10,7]
  | 31 => [31,20,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid10 : ∀s t a b c d : Bool,
    passes (encode 1 4 s t a b c d)=true →
    (picks10 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 4 s t a b c d) (picks10 (key s t a b c d))=true := by decide +kernel

private def picks11 : Nat → List Nat
  | 10 => [31,26,9,25,22,4,1]
  | 14 => [31,26,10,7]
  | 24 => [31,27,9,23]
  | 26 => [31,27,9,23]
  | 28 => [31,27,10,7]
  | 30 => [31,27,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid11 : ∀s t a b c d : Bool,
    passes (encode 1 5 s t a b c d)=true →
    (picks11 (key s t a b c d)).length≤8 ∧
    accepts (encode 1 5 s t a b c d) (picks11 (key s t a b c d))=true := by decide +kernel

private def picks12 : Nat → List Nat
  | 32 => [31,9]
  | 33 => [31,9]
  | 34 => [31,8,17,23]
  | 35 => [31,8,17,23]
  | 36 => [31,9]
  | 37 => [31,9]
  | 38 => [31,8,17,23]
  | 39 => [31,8,17,23]
  | 40 => [31,9]
  | 41 => [31,9]
  | 42 => [31,8,18,15]
  | 43 => [31,8,18,15]
  | 44 => [31,9]
  | 45 => [31,9]
  | 46 => [31,8,18,15]
  | 47 => [31,8,18,15]
  | 49 => [31,10,7]
  | 53 => [31,10,7]
  | 57 => [31,10,7]
  | 61 => [31,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid12 : ∀s t a b c d : Bool,
    passes (encode 2 0 s t a b c d)=true →
    (picks12 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 0 s t a b c d) (picks12 (key s t a b c d))=true := by decide +kernel

private def picks13 : Nat → List Nat
  | 40 => [31,9]
  | 42 => [31,8,18,15]
  | 44 => [31,9]
  | 46 => [31,8,18,15]
  | 49 => [31,10,7]
  | 53 => [31,10,7]
  | 57 => [31,10,7]
  | 61 => [31,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid13 : ∀s t a b c d : Bool,
    passes (encode 2 1 s t a b c d)=true →
    (picks13 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 1 s t a b c d) (picks13 (key s t a b c d))=true := by decide +kernel

private def picks14 : Nat → List Nat
  | 34 => [31,16,13]
  | 35 => [31,16,13]
  | 42 => [31,16,13]
  | 43 => [31,16,13]
  | 49 => [31,14,23,8]
  | 53 => [31,14,23,8]
  | 57 => [31,14,24,21]
  | 61 => [31,14,24,21]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid14 : ∀s t a b c d : Bool,
    passes (encode 2 2 s t a b c d)=true →
    (picks14 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 2 s t a b c d) (picks14 (key s t a b c d))=true := by decide +kernel

private def picks15 : Nat → List Nat
  | 42 => [31,20,30,27]
  | 48 => [31,21,30,8]
  | 49 => [31,22,19]
  | 52 => [31,21,30,8]
  | 53 => [31,22,19]
  | 56 => [31,21,31,28]
  | 57 => [31,22,19]
  | 60 => [31,21,31,28]
  | 61 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid15 : ∀s t a b c d : Bool,
    passes (encode 2 3 s t a b c d)=true →
    (picks15 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 3 s t a b c d) (picks15 (key s t a b c d))=true := by decide +kernel

private def picks16 : Nat → List Nat
  | 42 => [31,16,13]
  | 49 => [31,14,23,29]
  | 51 => [31,14,23,29]
  | 53 => [31,14,23,29]
  | 55 => [31,14,23,29]
  | 57 => [31,14,24,21]
  | 59 => [31,14,24,21]
  | 61 => [31,14,24,21]
  | 63 => [31,14,24,21]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid16 : ∀s t a b c d : Bool,
    passes (encode 2 4 s t a b c d)=true →
    (picks16 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 4 s t a b c d) (picks16 (key s t a b c d))=true := by decide +kernel

private def picks17 : Nat → List Nat
  | 42 => [31,20,30,27]
  | 48 => [31,21,30,16,13,3,30,18]
  | 49 => [31,22,19]
  | 50 => [31,21,30,16,13,3,31,28]
  | 51 => [31,22,19]
  | 52 => [31,21,30,16,13,4,1]
  | 53 => [31,22,19]
  | 54 => [31,21,30,16,13,4,1]
  | 55 => [31,22,19]
  | 56 => [31,21,31,28]
  | 57 => [31,22,19]
  | 58 => [31,21,31,28]
  | 59 => [31,22,19]
  | 60 => [31,21,31,28]
  | 61 => [31,22,19]
  | 62 => [31,21,31,28]
  | 63 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid17 : ∀s t a b c d : Bool,
    passes (encode 2 5 s t a b c d)=true →
    (picks17 (key s t a b c d)).length≤8 ∧
    accepts (encode 2 5 s t a b c d) (picks17 (key s t a b c d))=true := by decide +kernel

private def picks18 : Nat → List Nat
  | 8 => [31,3]
  | 9 => [31,3]
  | 10 => [31,2,17]
  | 11 => [31,2,17]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid18 : ∀s t a b c d : Bool,
    passes (encode 3 0 s t a b c d)=true →
    (picks18 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 0 s t a b c d) (picks18 (key s t a b c d))=true := by decide +kernel

private def picks19 : Nat → List Nat
  | 8 => [31,3]
  | 10 => [31,2,17]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid19 : ∀s t a b c d : Bool,
    passes (encode 3 1 s t a b c d)=true →
    (picks19 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 1 s t a b c d) (picks19 (key s t a b c d))=true := by decide +kernel

private def picks20 : Nat → List Nat
  | 10 => [31,10,7]
  | 11 => [31,10,7]
  | 25 => [31,8,23]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid20 : ∀s t a b c d : Bool,
    passes (encode 3 2 s t a b c d)=true →
    (picks20 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 2 s t a b c d) (picks20 (key s t a b c d))=true := by decide +kernel

private def picks21 : Nat → List Nat
  | 10 => [31,14,29]
  | 24 => [31,15,30]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid21 : ∀s t a b c d : Bool,
    passes (encode 3 3 s t a b c d)=true →
    (picks21 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 3 s t a b c d) (picks21 (key s t a b c d))=true := by decide +kernel

private def picks22 : Nat → List Nat
  | 10 => [31,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid22 : ∀s t a b c d : Bool,
    passes (encode 3 4 s t a b c d)=true →
    (picks22 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 4 s t a b c d) (picks22 (key s t a b c d))=true := by decide +kernel

private def picks23 : Nat → List Nat
  | 10 => [31,14,29]
  | 26 => [31,15,30]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid23 : ∀s t a b c d : Bool,
    passes (encode 3 5 s t a b c d)=true →
    (picks23 (key s t a b c d)).length≤8 ∧
    accepts (encode 3 5 s t a b c d) (picks23 (key s t a b c d))=true := by decide +kernel

private def picks24 : Nat → List Nat
  | 37 => [31,9]
  | 53 => [31,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid24 : ∀s t a b c d : Bool,
    passes (encode 4 0 s t a b c d)=true →
    (picks24 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 0 s t a b c d) (picks24 (key s t a b c d))=true := by decide +kernel

private def picks25 : Nat → List Nat
  | 53 => [31,10,7]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid25 : ∀s t a b c d : Bool,
    passes (encode 4 1 s t a b c d)=true →
    (picks25 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 1 s t a b c d) (picks25 (key s t a b c d))=true := by decide +kernel

private def picks26 : Nat → List Nat
  | 53 => [31,14,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid26 : ∀s t a b c d : Bool,
    passes (encode 4 2 s t a b c d)=true →
    (picks26 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 2 s t a b c d) (picks26 (key s t a b c d))=true := by decide +kernel

private def picks27 : Nat → List Nat
  | 52 => [31,21,3]
  | 53 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid27 : ∀s t a b c d : Bool,
    passes (encode 4 3 s t a b c d)=true →
    (picks27 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 3 s t a b c d) (picks27 (key s t a b c d))=true := by decide +kernel

private def picks28 : Nat → List Nat
  | 53 => [31,14,3]
  | 55 => [31,14,3]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid28 : ∀s t a b c d : Bool,
    passes (encode 4 4 s t a b c d)=true →
    (picks28 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 4 s t a b c d) (picks28 (key s t a b c d))=true := by decide +kernel

private def picks29 : Nat → List Nat
  | 38 => [31,20,3]
  | 52 => [31,21,3]
  | 53 => [31,22,19]
  | 54 => [31,21,3]
  | 55 => [31,22,19]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid29 : ∀s t a b c d : Bool,
    passes (encode 4 5 s t a b c d)=true →
    (picks29 (key s t a b c d)).length≤8 ∧
    accepts (encode 4 5 s t a b c d) (picks29 (key s t a b c d))=true := by decide +kernel

private def picks30 : Nat → List Nat
  | 0 => [31,3]
  | 1 => [31,3]
  | 2 => [31,2,11,17]
  | 3 => [31,2,11,17]
  | 8 => [31,3]
  | 9 => [31,3]
  | 10 => [31,2,11,17]
  | 11 => [31,2,11,17]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid30 : ∀s t a b c d : Bool,
    passes (encode 5 0 s t a b c d)=true →
    (picks30 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 0 s t a b c d) (picks30 (key s t a b c d))=true := by decide +kernel

private def picks31 : Nat → List Nat
  | 0 => [31,3]
  | 2 => [31,2,11,25,22,27]
  | 8 => [31,3]
  | 10 => [31,2,11,25,22,26,18]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid31 : ∀s t a b c d : Bool,
    passes (encode 5 1 s t a b c d)=true →
    (picks31 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 1 s t a b c d) (picks31 (key s t a b c d))=true := by decide +kernel

private def picks32 : Nat → List Nat
  | 2 => [31,10,7]
  | 3 => [31,10,7]
  | 10 => [31,10,7]
  | 11 => [31,10,7]
  | 17 => [31,8,17,2]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid32 : ∀s t a b c d : Bool,
    passes (encode 5 2 s t a b c d)=true →
    (picks32 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 2 s t a b c d) (picks32 (key s t a b c d))=true := by decide +kernel

private def picks33 : Nat → List Nat
  | 2 => [31,14,23,4,1,27]
  | 10 => [31,14,23,4,1,26,6]
  | 16 => [31,15,24,2]
  | 17 => [31,16,13]
  | 24 => [31,15,24,2]
  | 25 => [31,16,13]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid33 : ∀s t a b c d : Bool,
    passes (encode 5 3 s t a b c d)=true →
    (picks33 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 3 s t a b c d) (picks33 (key s t a b c d))=true := by decide +kernel

private def picks34 : Nat → List Nat
  | 2 => [31,10,7]
  | 10 => [31,10,7]
  | 19 => [31,8,17,23]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid34 : ∀s t a b c d : Bool,
    passes (encode 5 4 s t a b c d)=true →
    (picks34 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 4 s t a b c d) (picks34 (key s t a b c d))=true := by decide +kernel

private def picks35 : Nat → List Nat
  | 2 => [31,14,23,8]
  | 10 => [31,14,23,8]
  | 18 => [31,15,24,10,7,27]
  | 19 => [31,16,13]
  | 26 => [31,15,24,10,7,26,2,23]
  | 27 => [31,16,13]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem valid35 : ∀s t a b c d : Bool,
    passes (encode 5 5 s t a b c d)=true →
    (picks35 (key s t a b c d)).length≤8 ∧
    accepts (encode 5 5 s t a b c d) (picks35 (key s t a b c d))=true := by decide +kernel

theorem bounded_exit_script (ev od : Fin 6) (s t a b c d : Bool)
    (valid : passes (encode ev od s t a b c d)=true) :
    ∃ trail, trail.length≤8 ∧ accepts (encode ev od s t a b c d) trail=true := by
  fin_cases ev <;> fin_cases od
  · exact ⟨_,valid0 s t a b c d valid⟩
  · exact ⟨_,valid1 s t a b c d valid⟩
  · exact ⟨_,valid2 s t a b c d valid⟩
  · exact ⟨_,valid3 s t a b c d valid⟩
  · exact ⟨_,valid4 s t a b c d valid⟩
  · exact ⟨_,valid5 s t a b c d valid⟩
  · exact ⟨_,valid6 s t a b c d valid⟩
  · exact ⟨_,valid7 s t a b c d valid⟩
  · exact ⟨_,valid8 s t a b c d valid⟩
  · exact ⟨_,valid9 s t a b c d valid⟩
  · exact ⟨_,valid10 s t a b c d valid⟩
  · exact ⟨_,valid11 s t a b c d valid⟩
  · exact ⟨_,valid12 s t a b c d valid⟩
  · exact ⟨_,valid13 s t a b c d valid⟩
  · exact ⟨_,valid14 s t a b c d valid⟩
  · exact ⟨_,valid15 s t a b c d valid⟩
  · exact ⟨_,valid16 s t a b c d valid⟩
  · exact ⟨_,valid17 s t a b c d valid⟩
  · exact ⟨_,valid18 s t a b c d valid⟩
  · exact ⟨_,valid19 s t a b c d valid⟩
  · exact ⟨_,valid20 s t a b c d valid⟩
  · exact ⟨_,valid21 s t a b c d valid⟩
  · exact ⟨_,valid22 s t a b c d valid⟩
  · exact ⟨_,valid23 s t a b c d valid⟩
  · exact ⟨_,valid24 s t a b c d valid⟩
  · exact ⟨_,valid25 s t a b c d valid⟩
  · exact ⟨_,valid26 s t a b c d valid⟩
  · exact ⟨_,valid27 s t a b c d valid⟩
  · exact ⟨_,valid28 s t a b c d valid⟩
  · exact ⟨_,valid29 s t a b c d valid⟩
  · exact ⟨_,valid30 s t a b c d valid⟩
  · exact ⟨_,valid31 s t a b c d valid⟩
  · exact ⟨_,valid32 s t a b c d valid⟩
  · exact ⟨_,valid33 s t a b c d valid⟩
  · exact ⟨_,valid34 s t a b c d valid⟩
  · exact ⟨_,valid35 s t a b c d valid⟩

theorem encoded_exit_script (ev od : Fin 6) (s t a b c d : Bool)
    (valid : passes (encode ev od s t a b c d)=true) :
    ∃trail, accepts (encode ev od s t a b c d) trail=true := by
  obtain ⟨trail,_,ok⟩ := bounded_exit_script ev od s t a b c d valid
  exact ⟨trail,ok⟩

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.encoded_exit_script
