module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Integer comparisons for angular majorants. All rational constants are
scaled by the same factor. An upper bound on the negative of a function is
stored as a signed integer. -/
namespace Seven.Cert

def scale : ℤ := 10000000000000000
def mesh : ℤ := 4294967296
def signed (neg : Bool) : ℤ := if neg then -1 else 1
def piUpper (neg : Bool) : ℤ :=
  if neg then -7853981633974483 else 7853981633974484

def odds : ℕ → ℤ
  | 0 => 1
  | n+1 => odds n * (2*(n:ℤ)+1)

def series (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => series a b n * (2*(n:ℤ)+1) * b^2 +
    (-1:ℤ)^n * a^(2*n+1) * odds n * b

def atUpper (a b : ℤ) (neg : Bool) : ℤ :=
  let n := if neg then 24 else (25:ℕ)
  (signed neg * scale * series a b n) / (odds n * b^(2*n)) + 1

def smallUpper (a : ℤ) (neg : Bool) : ℤ :=
  if 2*a ≤ mesh then atUpper a mesh neg
  else piUpper neg + atUpper (mesh-a) (mesh+a) (!neg)

def ordinate (m : ℤ) (neg : Bool) : ℤ :=
  let a := mesh-2*m
  piUpper neg + (if 0 ≤ a then smallUpper a neg else smallUpper (-a) (!neg))

structure Line where
  lo : ℤ
  hi : ℤ
  c : ℤ
  d : ℤ
deriving Inhabited, Repr

def Line.mid (u : Line) := (u.lo+u.hi)/2

def Line.endOK (u : Line) (neg : Bool) (k : ℤ) : Bool :=
  let m := u.mid
  let j := m*m+(mesh-m)*(mesh-m)
  let r := if (if neg then decide (2*u.lo ≥ mesh) else decide (2*u.hi ≤ mesh)) then 0 else (2:ℤ)
  decide ((ordinate m neg * mesh^2 + r*scale*(k-m)^2)*j +
    signed neg * scale * mesh^3 * (m-k) ≤
      (u.c*mesh + u.d*k)*mesh*j)

def Line.chordOK (u : Line) (neg : Bool) : Bool :=
  (if neg then decide (2*u.hi ≤ mesh) else decide (mesh ≤ 2*u.lo)) &&
  decide (u.lo < u.hi) &&
  decide (ordinate u.lo neg * mesh ≤ u.c*mesh + u.d*u.lo) &&
  decide (ordinate u.hi neg * mesh ≤ u.c*mesh + u.d*u.hi)

def Line.ok (u : Line) (neg : Bool) : Bool :=
  decide (0 ≤ u.lo) && decide (u.lo ≤ u.hi) && decide (u.hi ≤ mesh) &&
    (u.chordOK neg || (u.endOK neg u.lo && u.endOK neg u.hi))

end Seven.Cert
