import Std

/- Independent replay in normalized coordinates. The base-six digits of a
layout choose independently the two named hexagon ports at each ordinary
pentagon. Ordinary ingress and egress are 0,1; the shield uses 3,2.
The six corridor vertices are 33 through 38. -/
namespace CleanReplay

abbrev Path := List Nat

structure Graph where
  start : Path
  neighbours : Array (List Nat)
  sockets : Array Bool

def digit (mask site : Nat) := (mask / (6^(site-1)))%6

def left (mask site : Nat) :=
  if site=0 then 1 else 2 + digit mask site / 2

def right (mask site : Nat) :=
  if site=0 then 4 else 2 + (left mask site - 2 + digit mask site%2 + 1)%3

def build (mask : Nat) (order : List Nat) : Graph := Id.run do
  let mut path := [30,31,32]
  for j in List.range 6 do
    let s := order[j]!
    let run := if s=0 then [3,4,0,1,2] else [0,4,3,2,1]
    path := path ++ [33+j] ++ run.map (fun x => 5*s+x)
  let hex := (List.range 6).map fun s =>
    (5*s+right mask s, 5*((s+1)%6)+left mask ((s+1)%6))
  let rims := (List.range 30).map fun p => (p, (p/5)*5 + (p+1)%5)
  let all := (path.zip (path.drop 1)) ++ [(2,30)] ++ hex ++ rims
  let mut nb : Array (List Nat) := Array.replicate 39 []
  for (x,y) in all do
    nb := nb.modify x fun ns => y::ns
    nb := nb.modify y fun ns => x::ns
  let sock := (List.range 39).map fun p =>
    p>=30 || (p/5 != 0 && p%5>=2 && p%5 != left mask (p/5) && p%5 != right mask (p/5))
  return ⟨path,nb,sock.toArray⟩

/-- Perform the original fixed-root orbit test. 0 means the orbit found an
exit, 1 means closure short of all six marks, 2 means closure on all six.
A fuel overrun returns 3 and is not accepted as a closed class. -/
def fixed (g : Graph) : Nat := Id.run do
  let mut bag := #[g.start.drop 2]
  let mut i := 0
  let mut touched := 0
  for _ in List.range 256 do
    if i==bag.size then return if touched==63 then 2 else 1
    let q := bag[i]!
    let t := q.getLast!
    if t==0 || t>=30 || g.sockets[t]! then return 0
    touched := touched ||| (1 <<< (t/5))
    for pivot in g.neighbours[t]! do
      let j := q.idxOf pivot
      if j+2<q.length then
        let next := q.take (j+1) ++ (q.drop (j+1)).reverse
        if !bag.contains next then bag := bag.push next
    i := i+1
  return 3

/-- Each pivot is checked against its actual edge. For the single allowed
exchange, split the old word after i and before j, check both new joins and
that the anchored port and the exit from any rooted corridor are preserved. -/
def replay (g : Graph) (ops : List Nat) : Option Nat := Id.run do
  let mut q := g.start
  let mut swaps := 0
  if q.length != 39 || q.eraseDups.length != 39 || !g.sockets[q.head!]! then return none
  for op in ops do
    if op==90 then
      if !g.sockets[q.getLast!]! then return none
      q := q.reverse
    else if op<39 then
      let j := q.idxOf op
      if j+2>=q.length || !(g.neighbours[q.getLast!]!).contains op then return none
      q := q.take (j+1) ++ (q.drop (j+1)).reverse
    else if op>=1000 then
      if swaps != 0 then return none
      let code := op-1000
      let i := code/8/64
      let j := code/8%64
      if j>=q.length || i+2>j then return none
      let middle := (q.drop (i+1)).take (j-i-1)
      let last := q.drop j
      let (one,two) := if code/4%2=1 then (last,middle) else (middle,last)
      let one := if code/2%2=1 then one.reverse else one
      let two := if code%2=1 then two.reverse else two
      if !(g.neighbours[q[i]!]!).contains one.head! ||
         !(g.neighbours[one.getLast!]!).contains two.head! then return none
      let next := q.take (i+1) ++ one ++ two
      if q.head!  !=  next.head! || (q.head!>=33 && q[1]!  !=  next[1]!) then return none
      q := next
      swaps := swaps+1
    else return none
  if q.getLast!  !=  0 then return none
  return some swaps

def readCase (s : String) : Option (Nat × Nat × Nat) := do
  let m :: o :: ops := s.splitOn " " | none
  let mask ← m.toNat?
  if mask>=7776 || o.length != 6 then none else
    let order := o.toList.map fun c => c.toNat - '0'.toNat
    if !o.toList.all Char.isDigit || order.any (· >= 6) || order.eraseDups.length != 6 ||
       order.getLast!  !=  0 then none else
      let g := build mask order
      if fixed g  !=  2 then none else
        let operations ← ops.mapM String.toNat?
        let swaps ← replay g operations
        let orderKey ← o.toNat?
        return (mask*1000000+orderKey, swaps, operations.length)

def data : String := include_str "clean-replays.txt"

def summary : Option (Nat × Nat × Nat) := Id.run do
  let mut previous := 0
  let mut count := 0
  let mut swaps := 0
  let mut longest := 0
  for row in data.splitOn "\n" do
    if !row.isEmpty then
      let some (key,used,len) := readCase row | return none
      if key<=previous then return none
      previous := key
      count := count+1
      swaps := swaps+used
      longest := max longest len
  return some (count,swaps,longest)

theorem all_certificates : summary=some (17904,2468,125) := by native_decide

#print axioms all_certificates
def orders : List (List Nat) := Id.run do
  let mut out := []
  let digits := [1,2,3,4,5]
  for a in digits do
    for b in digits do
      for c in digits do
        for d in digits do
          for e in digits do
            let row := [a,b,c,d,e,0]
            if row.eraseDups.length == 6 then out := row::out
  return out

/-- Compare the actual set of replay keys with every closed six-site core
in the full normalized universe. Any unknown (fuel-exhausted) or smaller
closed orbit makes this test fail, as does any missing or additional key. -/
def exhaustive : Option (Nat × Nat) := Id.run do
  let mut keys : Std.HashSet Nat := {}
  for row in data.splitOn "\n" do
    if !row.isEmpty then
      let m :: o :: _ := row.splitOn " " | return none
      let some m := m.toNat? | return none
      let some o := o.toNat? | return none
      keys := keys.insert (1000000*m+o)
  let mut total := 0
  let mut trapped := 0
  let catalogue := orders.map fun o => (o, o.foldl (fun a b=>10*a+b) 0)
  for mask in List.range 7776 do
    for (order,orderKey) in catalogue do
      let c := fixed (build mask order)
      if c != 0 && c != 2 then return none
      if ((c==2) != (keys.contains (1000000*mask+orderKey))) then return none
      total := total+1
      if c==2 then trapped := trapped+1
  return some (total,trapped)

theorem all_normalized_cores_covered : exhaustive=some (933120,17904) := by native_decide

#print axioms all_normalized_cores_covered
end CleanReplay
