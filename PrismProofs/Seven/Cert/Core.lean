module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Simultaneous evaluation of all coefficients of a trivariate polynomial.
The coefficient of X^i Y^j Z^k is stored in column i + a*(j + b*k).
The field mass bounds the sum of absolute values of the coefficients. -/

namespace Seven.Cert

structure Grid where
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
deriving Inhabited, Repr

def Grid.size (s : Grid) := s.a * s.b * s.c
def Grid.slot (s : Grid) (x y z : ℕ) := x + s.a * (y + s.b * z)
def Grid.base (s : Grid) : ℕ := 2^(s.w+1)

structure P where
  code : ℤ
  mass : ℕ
  dx : ℕ
  dy : ℕ
  dz : ℕ
deriving Inhabited, Repr

def lit (n : ℤ) : P := ⟨n, n.natAbs, 0, 0, 0⟩
def pX (s : Grid) : P := ⟨(s.base : ℤ), 1, 1, 0, 0⟩
def pY (s : Grid) : P := ⟨↑(s.base^s.a : ℕ), 1, 0, 1, 0⟩
def pZ (s : Grid) : P := ⟨↑(s.base^(s.a*s.b) : ℕ), 1, 0, 0, 1⟩
instance : Add P where
  add p q := ⟨p.code+q.code, p.mass+q.mass, max p.dx q.dx, max p.dy q.dy, max p.dz q.dz⟩
instance : Neg P where
  neg p := ⟨-p.code, p.mass, p.dx, p.dy, p.dz⟩
instance : Sub P where sub p q := p + -q
instance : Mul P where
  mul p q := ⟨p.code*q.code, p.mass*q.mass, p.dx+q.dx, p.dy+q.dy, p.dz+q.dz⟩

def marks (w n : ℕ) : ℕ := (2^((w+1)*n)-1)/(2^(w+1)-1) * 2^w
def bitsOK (w n : ℕ) (z : ℤ) : Bool :=
  let m := marks w n
  (((z + ↑m).toNat &&& m) == m)
def P.ok (p : P) (s : Grid) : Bool :=
  decide (p.dx < s.a) && decide (p.dy < s.b) && decide (p.dz < s.c) &&
    decide (p.mass < 2^s.w) && bitsOK s.w s.size p.code
def P.strict (p : P) (s : Grid) : Bool := (p - lit 1).ok s

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Point.nonneg (t : Point) : Prop := 0 ≤ t.x ∧ 0 ≤ t.y ∧ 0 ≤ t.z

def Rep (s : Grid) (t : Point) (p : P) (v : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x y z : ι → ℕ) (u : ι → ℤ),
    (∀ i, x i ≤ p.dx ∧ y i ≤ p.dy ∧ z i ≤ p.dz) ∧
    (∑ i, (u i).natAbs) ≤ p.mass ∧
    p.code = ∑ i, u i * (s.base : ℤ) ^ s.slot (x i) (y i) (z i) ∧
    v = ∑ i, (u i : ℝ) * t.x ^ x i * t.y ^ y i * t.z ^ z i

end Seven.Cert
