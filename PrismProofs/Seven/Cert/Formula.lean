module

public import PrismProofs.Seven.Cert.AngleCode

@[expose] public section

/-! Homogeneous polynomial recipes used by both the checker and the
real-valued interpretation. The two charts use the same test once
the three denominators and the angle arguments have been computed. -/

namespace Seven.Cert

inductive Row
  | pole | zero | one | two | three
deriving DecidableEq, Inhabited, Repr

structure Rates where
  k : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
deriving Repr

def rates (r : Row) (neg : Bool) : Rates :=
  match r with
  | .pole => ⟨93834768285665411,55278640450004207,50557280900008413,
      if neg then 50557280900008412 else 50557280900008413⟩
  | .zero => ⟨99360000000000000,54800000000000000,54800000000000000,54800000000000000⟩
  | .one => ⟨96150000000000000,54800000000000000,52600000000000000,52600000000000000⟩
  | .two => ⟨92940000000000000,52600000000000000,52600000000000000,50400000000000000⟩
  | .three => ⟨89730000000000000,50400000000000000,50400000000000000,50400000000000000⟩

structure Lines where
  x : Line
  y : Line
  z : Line
deriving Inhabited, Repr

structure Branch (α : Type) where
  num : α
  raw : α
  cap : α

structure Frame (α : Type) where
  test : α
  w : α
  x : α
  y : α
  z : α
  a : Branch α
  b : Branch α
  c : Branch α

section
variable {α : Type} [Add α] [Sub α] [Mul α] (k : ℤ → α)

/-- The unsigned length ratio is n/d and H*d = g/h. -/
def branch (n d g h : α) : Branch α :=
  let j := (n*n+d*d)*h
  ⟨k 90*g*n, k 90*j, k 50*j+g*(k 10*n+k 21*d)⟩

def posFrame (p P q Q r R : α) : Frame α :=
  let x := P-p
  let y := Q-q
  let z := R-r
  let H := x*y*r+x*q*z+p*y*z-p*q*r
  ⟨H, P*Q*R, p*Q*R, P*q*R, P*Q*r,
    branch k x p H (q*r), branch k y q H (p*r), branch k z r H (p*q)⟩

def negFrame (a c d t p e : α) : Frame α :=
  let b := c-a
  let f := e-p
  let v := d*d+(t-d)*(t-d)
  let V := p*v*b+a*e*d*t
  let X := f*b*t*t+V
  let D := f*b*d*t
  ⟨f*f*b*t*t-p*V, X*t*e, D*e*t, X*p*d, X*d*e,
    branch k (X-D) D (a*t*t*f*e) p,
    branch k (e*t-p*d) (p*d) (a*t*e) b, branch k (t-d) d (a*t*e) (b*p)⟩

def frame (neg : Bool) (p P q Q r R : α) : Frame α :=
  if neg then negFrame k p P q Q r R else posFrame k p P q Q r R

def cost (w : Rates) (L : Lines) (f : Frame α) : α :=
  k (-scale*w.k)*f.w +
    k w.x*(k L.x.c*f.w+k L.x.d*f.x) +
    k w.y*(k L.y.c*f.w+k L.y.d*f.y) +
    k w.z*(k L.z.c*f.w+k L.z.d*f.z)

def margin (neg : Bool) (f : Frame α) (u a b c : α) : α :=
  k (scale*scale)*((f.a.num*b+a*f.b.num)*c+a*b*(k (signed neg)*f.c.num))*f.w -
    u*(a*b*c)

end

end Seven.Cert
