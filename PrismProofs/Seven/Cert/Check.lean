module

public import PrismProofs.Seven.Cert.Core
public import PrismProofs.Seven.Cert.Formula

@[expose] public section

/-! A terminating checker for a single angular inequality on a dyadic box. -/
namespace Seven.Cert

def grid (neg : Bool) : Grid :=
  if neg then ⟨6,12,9,511⟩ else ⟨6,6,6,511⟩

structure Part where
  l : ℤ
  h : ℤ
  den : ℤ
deriving Inhabited, Repr

def Part.left (p : Part) : Part := ⟨2*p.l,p.l+p.h,2*p.den⟩
def Part.right (p : Part) : Part := ⟨p.l+p.h,2*p.h,2*p.den⟩

structure Box where
  x : Part
  y : Part
  z : Part
deriving Inhabited, Repr

def full : Box := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩

inductive Axis | x | y | z
deriving Inhabited, Repr

def Box.mapSide (B : Box) (i : Axis) (f : Part → Part) : Box :=
  match i with
  | .x => ⟨f B.x,B.y,B.z⟩
  | .y => ⟨B.x,f B.y,B.z⟩
  | .z => ⟨B.x,B.y,f B.z⟩

def Part.num {α : Type} [Add α] [Mul α] (p : Part) (k : ℤ → α) (u : α)
    (rev : Bool) : α :=
  if rev then k p.l + k p.h * u else k p.h + k p.l * u

def Part.divisor {α : Type} [Add α] [Mul α] (p : Part) (k : ℤ → α) (u : α) : α :=
  k p.den * (k 1 + u)

def build {α : Type} [Add α] [Sub α] [Mul α] (k : ℤ → α)
    (B : Box) (neg : Bool) (x y z : α) : Frame α :=
  frame k neg (B.x.num k x neg) (B.x.divisor k x)
    (B.y.num k y false) (B.y.divisor k y)
    (B.z.num k z false) (B.z.divisor k z)

def packed (B : Box) (neg : Bool) : Frame P :=
  let s := grid neg
  build lit B neg (pX s) (pY s) (pZ s)

def Box.wrongOrder (B : Box) : Bool :=
  decide (B.y.h*B.x.den ≤ B.x.l*B.y.den) ||
    decide (B.z.h*B.y.den ≤ B.y.l*B.z.den)

def excluded (B : Box) (neg : Bool) : Bool :=
  if neg then (packed B neg).test.strict (grid neg) else B.wrongOrder

def Line.encloses (u : Line) (s : Grid) (x w : P) : Bool :=
  (lit mesh*x - lit u.lo*w).ok s && (lit u.hi*w - lit mesh*x).ok s

def Lines.enclose (L : Lines) (s : Grid) (f : Frame P) : Bool :=
  L.x.encloses s f.x f.w && L.y.encloses s f.y f.w && L.z.encloses s f.z f.w

def Lines.near (L : Lines) : Bool :=
  decide (420798*mesh ≤ L.x.lo*1000000) && decide (L.x.hi*1000000 ≤ 420817*mesh) &&
  decide (579183*mesh ≤ L.y.lo*1000000) && decide (L.y.hi*1000000 ≤ 579202*mesh) &&
  decide (579183*mesh ≤ L.z.lo*1000000) && decide (L.z.hi*1000000 ≤ 579202*mesh)

def Lines.valid (L : Lines) (neg : Bool) : Bool :=
  L.x.ok false && L.y.ok false && L.z.ok neg

def selectMax (s : Grid) (f : Branch P) (next : P → Bool) : Bool :=
  if (f.raw-f.cap).ok s then next f.raw
  else if (f.cap-f.raw).ok s then next f.cap
  else next f.raw && next f.cap

def selectLast (s : Grid) (neg : Bool) (f : Branch P) (next : P → Bool) : Bool :=
  if neg then next f.raw || next f.cap else selectMax s f next

def comparison (s : Grid) (neg : Bool) (r : Row) (L : Lines) (f : Frame P) : Bool :=
  let u := cost lit (rates r neg) L f
  selectMax s f.a fun a =>
  selectMax s f.b fun b =>
  selectLast s neg f.c fun c =>
    (margin lit neg f u a b c).strict s

inductive Tree where
  | skip
  | close (L : Lines)
  | near (L : Lines)
  | split (i : Axis) (left right : Tree)

def Tree.check (neg : Bool) (r : Row) (B : Box) : Tree → Bool
  | .skip => excluded B neg
  | .near L => !neg && decide (r = .pole) && L.near && L.enclose (grid neg) (packed B neg)
  | .close L =>
    let f := packed B neg
    L.valid neg && L.enclose (grid neg) f && comparison (grid neg) neg r L f
  | .split i a b =>
    Tree.check neg r (B.mapSide i Part.left) a && Tree.check neg r (B.mapSide i Part.right) b

end Seven.Cert
