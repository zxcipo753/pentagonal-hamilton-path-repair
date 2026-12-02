import TipKernel

namespace CubicTrap.PentagonFactor.TileCertificate
open Posa PosaExchange PentEscape
abbrev Colour := Fin 5
abbrev Mark := Fin 6

/-- The matching colour of each clockwise edge of the normalized hexagon. -/
def colour (j : Mark) : Colour := ![4,0,1,4,0,1] j

def perms : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

/-- Cyclic visit labels with the three even marks in the first half. -/
def labels (ev od : Fin 6) (k : Mark) : Mark :=
  if k.val<3 then ((2*(perms ev ⟨k.val%3,Nat.mod_lt _ (by decide)⟩).val:ℕ):Mark)
  else ((2*(perms od ⟨k.val%3,Nat.mod_lt _ (by decide)⟩).val+1:ℕ):Mark)

theorem labels_cover (v : Mark → Mark) (inj : Function.Injective v)
    (par : ∀k,(v k).val%2=0 ↔ k.val<3) :
    ∃ev od,labels ev od=v := by
  have tripleEven : ∀a b c : Mark, a≠b → a≠c → b≠c → a.val%2=0 → b.val%2=0 → c.val%2=0 →
      ∃t : Fin 6,labels t 0 0=a ∧ labels t 0 1=b ∧ labels t 0 2=c := by decide
  have tripleOdd : ∀a b c : Mark, a≠b → a≠c → b≠c → a.val%2≠0 → b.val%2≠0 → c.val%2≠0 →
      ∃t : Fin 6,labels 0 t 3=a ∧ labels 0 t 4=b ∧ labels 0 t 5=c := by decide
  obtain ⟨ev,he⟩ := tripleEven (v 0) (v 1) (v 2) (fun h=>(by decide : (0:Mark)≠1) (inj h))
    (fun h=>(by decide : (0:Mark)≠2) (inj h)) (fun h=>(by decide : (1:Mark)≠2) (inj h))
    ((par 0).mpr (by decide)) ((par 1).mpr (by decide)) ((par 2).mpr (by decide))
  obtain ⟨od,ho⟩ := tripleOdd (v 3) (v 4) (v 5) (fun h=>(by decide : (3:Mark)≠4) (inj h))
    (fun h=>(by decide : (3:Mark)≠5) (inj h)) (fun h=>(by decide : (4:Mark)≠5) (inj h))
    (fun h=>(by decide : ¬(3:Mark).val<3) ((par 3).mp h))
    (fun h=>(by decide : ¬(4:Mark).val<3) ((par 4).mp h))
    (fun h=>(by decide : ¬(5:Mark).val<3) ((par 5).mp h))
  exact ⟨ev,od,funext (fun j=>by fin_cases j <;> first | exact he.1 | exact he.2.1 | exact he.2.2 | exact ho.1 | exact ho.2.1 | exact ho.2.2)⟩

/-- Actual ingress and egress colours at the successive marked blocks. -/
structure Layout where
  visit : Mark → Mark
  ingress : Mark → Colour
  egress : Mark → Colour

def alt (s : Bool) : Colour := if s then 3 else 2

def shift (t : Colour) (s : Bool) : Colour := if s then t+1 else t-1

def encode (ev od : Fin 6) (s t a b c d : Bool) : Layout :=
  let x := alt s
  let y := alt t
  let X := alt (!s)
  let Y := alt (!t)
  ⟨labels ev od,![shift x a,x,X,shift y c,y,Y],![x,X,shift X b,y,Y,shift Y d]⟩

/-- Conditions used by the rotation certificate, including the colours
at the distinguished block and at the two longer exterior segments. -/
def passes (l : Layout) : Bool := (List.finRange 6).all fun k=>
  let j:=l.visit k
  let a:=l.ingress k
  let d:=l.egress k
  let long:= k==2 || k==5
  let next := l.visit (k+1)
  (if j==0 then a==3 && d==2 else
    a != colour j && a != colour (j-1) && d != colour j && d != colour (j-1)) &&
  (!(long && (next==j+1 || next==j-1)) || d != l.ingress (k+1))

def number (j : Mark) (c : Colour) : Nat := 5*j.val+c.val

def rimWord (l : Layout) (k : Mark) : List Nat :=
  let a := l.ingress k
  let d := l.egress k
  (List.finRange 5).map (fun m=>number (l.visit k) (a+m*(a-d)))

def start (l : Layout) : Mark := ((List.finRange 6).find? (fun k=>l.visit k==0)).getD 0

def initial (l : Layout) : List Token := (List.finRange 6).flatMap fun n=>
  let k:=start l + 1 + n
  ((30+n.val)::rimWord l k).map (fun u=>(u,false))

def decodeMark (u : Nat) : Mark := ((u/5:ℕ):Mark)
def decodeColour (u : Nat) : Colour := (u:Colour)

def chord (u v : Nat) : Bool :=
  let a:=decodeMark u
  let b:=decodeMark v
  let c:=decodeColour u
  let d:=decodeColour v
  (a==b && (d==c+1 || d==c-1)) ||
   (c==d && ((b==a+1 && c==colour a) || (a==b+1 && c==colour b)))

def terminal (l : Layout) (u : Nat) : Bool :=
  if u≥30 then false else
  if decodeMark u==0 then decodeColour u==0 else
  (List.finRange 6).any fun k=>
    let j:=l.visit k
    let c:=decodeColour u
    decodeMark u==j && c != colour j && c != colour (j-1) && c != l.ingress k && c != l.egress k

def accepts (l : Layout) (steps : List Nat) : Bool :=
  (((replay chord (initial l) steps).bind (fun q=>q.getLast?)).map (fun t=>terminal l t.1)).getD false

theorem accepted_exit {l : Layout} {steps : List Nat} (cert : accepts l steps=true)
    (word : Nat → List α) (site : Nat → α) (single : ∀j,j<30 → word j=[site j])
    (e : α → α → Bool) (legal : ∀u v,chord u v=true → e (site u) (site v)=true) :
    ∃Q z, Rooted e (expand word (initial l)) Q ∧ Q.getLast?=some (site z) ∧ terminal l z=true := by
  cases result : replay chord (initial l) steps with
  | none => simp [accepts,result] at cert
  | some q =>
    cases last : q.getLast? with
    | none => simp [accepts,result,last] at cert
    | some t =>
      have goal : terminal l t.1=true := by simpa [accepts,result,last] using cert
      have bound : t.1<30 := by
        by_contra! large
        simp [terminal,large] at goal
      obtain ⟨run,tip⟩ := replay_tip word site single chord legal _ _ result last bound
      exact ⟨_,_,run,tip,goal⟩

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.accepted_exit
