import ElevenAtlasReplay
import Std.Sat.CNF

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage
open ElevenAtlas
open Std.Sat

/-- The destination of one of the three outgoing arcs at a physical label. -/
def step (r x j : Nat) : Nat :=
  let b := x / 5
  let c := x % 5
  if j=0 then 5*b+(c+4)%5
  else if j=1 then 5*b+(c+1)%5
  else if b<11 then 5*(11+(b+r^c)%11)+c else 5*((b+11-(r^c)%11)%11)+c

def nbhd (r x : Nat) := [step r x 0,step r x 1,step r x 2]

def hole (r hh : Nat) := step r (5*(step r 2 2/5)+hh) 2

abbrev Arc := Nat × Nat
abbrev Clause := CNF.Clause Arc

def var (r : Nat) (e : Arc) := if e.1<110 ∧ e.2∈nbhd r e.1 then 3*e.1+(nbhd r e.1).idxOf e.2 else 330

def yes (e : Arc) : Arc × Bool := (e,true)
def no (e : Arc) : Arc × Bool := (e,false)

def apart (a b c : Arc) : List Clause :=
  [[no a,no b],[no a,no c],[no b,no c]]

def localClauses (r hh miss x : Nat) : List Clause :=
  let a := step r x 0
  let b := step r x 1
  let c := step r x 2
  let out : List Arc := [(x,a),(x,b),(x,c)]
  let inc : List Arc := [(a,x),(b,x),(c,x)]
  let h := hole r hh
  apart (x,a) (x,b) (x,c) ++ apart (a,x) (b,x) (c,x) ++
    (if x=0 ∨ x=h then inc.map (fun u => [no u]) else [inc.map yes]) ++
    (if x=h then out.map (fun u => [no u]) else []) ++
    (if x=0 then [out.map yes] else []) ++
    (if x%5=miss then [[no (x,c)]] else []) ++
    ((nbhd r x).filter (x<·)).map (fun y=>[no (x,y),no (y,x)])

def stripClauses (r : Nat) : List Clause :=
  [[yes (1,2)],[yes (2,3)],[yes (3,4)],((nbhd r 4).map (fun y=>yes (4,y)))]

/-- A malformed exclusion imposes the tautological constraint. -/
def trivialClause : Clause := [yes (0,1),no (0,1)]

/-- Emit the negative directed arcs in a little-endian radix-128 order.
A malformed length or digit produces the tautology at the end of the clause. -/
def rowPart : Nat → Nat → Nat → Clause
  | 0,_,k => if k=0 then [] else trivialClause
  | n+1,x,k => if k%128=0 then trivialClause
    else no (x,k%128-1)::rowPart n (k%128-1) (k/128)

def rowClause (row : Nat×Nat) : Clause :=
  if row.1%128=1 then rowPart 108 0 (row.1/128) else trivialClause

def cutClause (r hh : Nat) (C : List Nat) : Clause :=
  if 0 ∉ C ∧ C.any (fun x => x<110 && x != hole r hh) then
    C.flatMap fun x=> ((nbhd r x).filter (fun y=> y∉C)).map (fun y => yes (y,x))
  else trivialClause

def chartClauses (r hh miss : Nat) (rows : List (Nat×Nat)) (cuts : List (List Nat)) : List Clause :=
  (List.range 110).flatMap (localClauses r hh miss) ++ stripClauses r ++
    rows.map rowClause ++ cuts.map (cutClause r hh)

def chartCNF (r hh miss : Nat) (rows : List (Nat×Nat)) (cuts : List (List Nat)) : CNF Nat :=
  (chartClauses r hh miss rows cuts).map (fun c=>c.map (fun (e,b)=>(var r e,b)))

end CubicTrap.HaarPentagon.ElevenAtlasCoverage
