import Std
namespace NativeCell
def argAux {α : Type} (r : α → α → Prop) [DecidableRel r] (a : Option α) (b : α) : Option α :=
  Option.casesOn a (some b) fun c => if r b c then some b else some c

def argmin {α : Type} (f : α→Nat) (L : List α) := L.foldl (argAux fun b c=>f b<f c) none
def step (r x j : Nat) : Nat :=
  let b := x / 5
  let c := x % 5
  if j=0 then 5*b+(c+4)%5
  else if j=1 then 5*b+(c+1)%5
  else if b<11 then 5*(11+(b+r^c)%11)+c else 5*((b+11-(r^c)%11)%11)+c

def hole (r hh : Nat) := step r (5*(step r 2 2/5)+hh) 2

def maskWord : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| maskWord xs

def localDegrees (h d b m w : Nat) : Bool :=
  (List.range 5).all fun c =>
    let x := 5*b+c
    (w.testBit ((c+4)%5)).toNat + (w.testBit c).toNat + (m.testBit c).toNat ==
      (if x=h then 0 else if x=0 ∨ x=d then 1 else 2)

def goodLocal (h d b m w : Nat) : Bool :=
  m != 0 && localDegrees h d b m w &&
    (b != 0 || (w.testBit 1 && w.testBit 2 && w.testBit 3))

def blockTable (h d b m : Nat) : Nat :=
  ((List.range 32).find? (goodLocal h d b m)).getD 32

def rimTable (h d : Nat) : Array Nat := (List.range (22*32)).toArray.map fun i =>
  blockTable h d (i/32) (i%32)

def maskDomain (table : Array Nat) (b : Nat) : Nat :=
  maskWord ((List.range 32).filter (fun m => table.getD (b*32+m) 32 < 32))

def initialDomains (table : Array Nat) : Array Nat := Array.ofFn (fun b : Fin 22=>maskDomain table b.val)

def onWord (c : Fin 5) : Nat :=
  #[2863311530,3435973836,4042322160,4278255360,4294901760].getD c.val 0

def portWord (c : Fin 5) (v : Bool) : Nat :=
  if v then onWord c else 4294967295 ^^^ onWord c

structure Work where
  dom : Array Nat
  todo : List (Fin 22)

def revise (r : Nat) (b : Fin 22) (w : Work) (c : Fin 5) : Option Work :=
  let u:=w.dom.getD b.val 0
  let force := if (u &&& portWord c true)=0 then some false
    else if (u &&& portWord c false)=0 then some true else none
  match force with
  | none => some w
  | some bit =>
    let j : Fin 22 := ⟨(step r (5*b.val+c.val) 2/5)%22,Nat.mod_lt _ (by decide)⟩
    let old:=w.dom.getD j.val 0
    let fresh:=old &&& portWord c bit
    if fresh=0 then none else if fresh=old then some w
    else some ⟨w.dom.setIfInBounds j.val fresh,j::w.todo⟩

def propagate (r : Nat) : Nat → Work → Option (Array Nat)
  | 0,w => some w.dom
  | n+1,w => match w.todo with
    | [] => some w.dom
    | b::rest => do
      let after ← (List.finRange 5).foldlM (revise r b) ⟨w.dom,rest⟩
      propagate r n after

def propagateDomains (r : Nat) (dom : Array Nat) (todo : List (Fin 22)) :=
  propagate r 128 ⟨dom,todo⟩

def population (w : Nat) : Nat :=
  let a:=w-((w>>>1) &&& 1431655765)
  let b:=(a &&& 858993459)+((a>>>2) &&& 858993459)
  let c:=(b+(b>>>4)) &&& 252645135
  ((c*16843009)>>>24) &&& 255

def wordIndex (w : Nat) := population (w-1)

def singletonWord (w : Nat) : Bool := w==1 <<< wordIndex w

def pivot (D : Array Nat) : Option (Fin 22) :=
  argmin (fun b : Fin 22=>population (D.getD b.val 0)) ((List.finRange 22).filter (fun b=>!singletonWord (D.getD b.val 0)))

def decoded (D:Array Nat) : Array Nat :=
  Array.ofFn (fun b : Fin 22=>wordIndex (D.getD b.val 0))

def branchAll (r : Nat) (leaf:Array Nat→Bool) :
    Nat → Array Nat → List (Fin 22) → Bool
  | fuel,D,todo =>
    match propagateDomains r D todo with
    | none => true
    | some T =>
      match pivot T with
      | none => leaf (decoded T)
      | some b =>
        match fuel with
        | 0 => false
        | n+1 => (List.finRange 32).all fun v =>
          !(T.getD b.val 0).testBit v.val ||
            branchAll r leaf n (T.setIfInBounds b.val (1 <<< v.val)) [b]

def allAssignments (r : Nat) (initial : Array Nat) (leaf:Array Nat→Bool) : Bool :=
  branchAll r leaf 22 initial (List.finRange 22)

def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+256*pack xs

def pair (P : List Nat) : Nat × Nat := (pack P,pack P.reverse)

def byteHot (w j : Nat) := (w >>> (8*j)) &&& 255

def flipHot (n k : Nat) (s : Nat×Nat) : Nat×Nat :=
  let a:=8*k
  let b:=8*(n-k)
  let lowA:=s.1 &&& ((1 <<< a)-1)
  let lowB:=s.2 &&& ((1 <<< b)-1)
  (lowA+(lowB <<< a), (s.1 >>> a)+((s.2 >>> b) <<< b))

def pivotHot (edge : Nat→Nat→Bool) (n j : Nat) (s : Nat×Nat) : Option (Nat×Nat) :=
  if j<n ∧ edge (s.2 &&& 255) (byteHot s.1 j)=true then some (flipHot n (j+1) s) else none

def goalUsing (edge : Nat→Nat→Bool) (h : Nat) (s : Nat×Nat) :=
  let a:=s.1%256
  let b:=s.2%256
  edge a h || edge b h || edge b a

def ones109 : Nat := (256^109-1)/255

def high109 : Nat := 128*ones109

def locateLabel (w label : Nat) : Nat :=
  let a := (high109 - (w ^^^ (label * ones109))) &&& high109
  let (b,j0) := if a >>> 512 == 0 then (a,0) else (a >>> 512,0+64)
  let (c,j1) := if b >>> 256 == 0 then (b,j0) else (b >>> 256,j0+32)
  let (d,j2) := if c >>> 128 == 0 then (c,j1) else (c >>> 128,j1+16)
  let (e,j3) := if d >>> 64 == 0 then (d,j2) else (d >>> 64,j2+8)
  let (f,j4) := if e >>> 32 == 0 then (e,j3) else (e >>> 32,j3+4)
  let (g,j5) := if f >>> 16 == 0 then (f,j4) else (f >>> 16,j4+2)
  if g >>> 8 == 0 then j5 else j5+1

def choose (near : Nat→Fin 3→Nat) (tip pred prior : Nat) : Nat :=
  let x := near tip 0
  let y := near tip 1
  if x != pred && x != prior then x else if y != pred && y != prior then y else near tip 2

def phaseLoop (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool)
    (origin : Nat) : Nat → Nat → Nat×Nat → Bool
  | 0,_,s => observe s
  | fuel+1,prior,s =>
    if observe s then true else
      let t := choose near (s.2 % 256) ((s.2 >>> 8) % 256) prior
      match pivotHot edge 109 (locateLabel s.1 t) s with
      | none => false
      | some u => if u.1==origin then false else phaseLoop edge near observe origin fuel t u

def phase (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool) (fuel : Nat) (s : Nat×Nat) :=
  phaseLoop edge near observe s.1 fuel 255 s

def oneSwitchTest (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (observe : Nat×Nat→Bool)
    (fuel : Nat) (s : Nat×Nat) : Bool :=
  phase edge near observe fuel s ||
    phase edge near observe fuel s.swap ||
    phase edge near (fun u=>phase edge near observe fuel u.swap) fuel s

def directionWord (rim : Array Nat) (j : Nat) : Nat :=
  let c:=j%5
  let b:=j/160
  let m:=j/5%32
  let w:=rim.getD (32*b+m) 32
  (w.testBit ((c+4)%5)).toNat+2*(w.testBit c).toNat+4*(m.testBit c).toNat

def transitions (rim : Array Nat) : Array Nat := Array.ofFn (fun j : Fin (22*32*5)=>directionWord rim j.val)

def neighbourArray (r : Nat) : Array Nat := Array.ofFn fun j : Fin 330 =>
  step r (j.val/3) (j.val%3)

def movesAt (trn : Array Nat) (words : Array Nat) (x : Nat) : Nat :=
  let b:=x/5
  trn.getD (160*b+5*words.getD b 32+x%5) 0

def walkAll (ng trn words : Array Nat) (d : Nat) (test : Nat×Nat→Bool) :
    Nat → Nat → Nat → List Nat → Bool → Bool
  | 0,x,_,rev,strip => x != d || !strip || test (pair (x::rev).reverse)
  | n+1,x,prev,rev,strip =>
    let mask:=movesAt trn words x
    let go (i : Nat) :=
      let y:=ng.getD (3*x+i) 110
      !mask.testBit i || y==prev || walkAll ng trn words d test n y x (x::rev) (strip || (x==1 && y==2))
    go 0 && go 1 && go 2

def allLeaf (ng trn words : Array Nat) (d : Nat) (test : Nat×Nat→Bool) : Bool :=
  walkAll ng trn words d test 108 0 110 [] false

def edgeTable (r : Nat) : Array Nat := Array.ofFn fun x : Fin 110 =>
  (2^(step r x 0) ||| 2^(step r x 1)) ||| 2^(step r x 2)

def nearTable (r : Nat) : Array Nat := Array.ofFn fun i : Fin 330 => step r (i.val/3) (i.val%3)

def tableNear (T : Array Nat) (x : Nat) (i : Fin 3) := T.getD (3*x+i.val) 110

def tableEdge (T : Array Nat) (x y : Nat) := (T.getD x 0).testBit y


def cell (r k d fuel mode : Nat) : Bool :=
  let h:=hole r k
  let R:=rimTable h d
  let N:=neighbourArray r
  let T:=transitions R
  let near := tableNear N
  let E:=edgeTable r
  let edge := tableEdge E
  let test := if mode=0 then (fun _=>true) else oneSwitchTest edge near (goalUsing edge h) fuel
  allAssignments r (initialDomains R) (allLeaf N T · d test)

end NativeCell

def main (args : List String) : IO UInt32 := do
  let num (i fallback : Nat) := ((args[i]?.bind String.toNat?).getD fallback)
  let start ← IO.monoMsNow
  let r:=num 0 3
  let hh:=num 1 4
  let d:=num 2 86
  let f:=num 3 4096
  let mode:=num 4 1
  let valid ← if NativeCell.cell r hh d f mode then pure true else pure false
  let stop ← IO.monoMsNow
  IO.println s!"{r} {hh} {d} {f} {mode} {valid} {stop-start}ms"
  return if valid then 0 else 1
