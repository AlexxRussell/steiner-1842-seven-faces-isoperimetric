module

public import PrismProofs.Seven.Cert.Formula
public import PrismProofs.Seven.Prices

@[expose] public section

/-! Interpretation of the polynomial data as a statement about signed
charges. All quantities in this file are real, including the evaluated
denominators. -/
noncomputable section
open Real
namespace Seven.Cert

def Row.score (r : Row) : ℝ → ℝ → ℝ → ℝ :=
  match r with
  | .pole => poleRow
  | .zero => markRow false false false
  | .one => markRow true false false
  | .two => markRow true true false
  | .three => markRow true true true

def total (H x y z : ℝ) := charge H x + charge H y + charge H z

def Row.wins (r : Row) (H x y z : ℝ) : Prop :=
  r.score x y z < total H x y z ∨
    r = .pole ∧ r.score x y z = total H x y z ∧ prismEq x y z

def ik (n : ℤ) : ℝ := n
def rsign (neg : Bool) : ℝ := signed neg

structure Ordered (H x y z : ℝ) : Prop where
  pos : 0 < H
  form : H = x*y+y*z+z*x-1
  zy : z ≤ y
  yx : y ≤ x
  sum : 0 < y+z

def Branch.value (b : Branch ℝ) : ℝ := b.num / max b.raw b.cap

structure Branch.Valid (b : Branch ℝ) : Prop where
  raw : 0 < b.raw
  cap : 0 < b.cap
  num : 0 ≤ b.num

structure Represents (f : Frame ℝ) (neg : Bool) (H x y z : ℝ) : Prop where
  ordered : Ordered H x y z
  side : 0 ≤ rsign neg * z
  test : neg = true → f.test ≤ 0
  pos : 0 < f.w
  ax : f.x / f.w = 1 / (1+x)
  ay : f.y / f.w = 1 / (1+y)
  az : f.z / f.w = 1 / (1+rsign neg * z)
  va : f.a.Valid
  vb : f.b.Valid
  vc : f.c.Valid
  ga : charge H x = f.a.value
  gb : charge H y = f.b.value
  gc : charge H z = rsign neg * f.c.value

def localBox (x y z : ℝ) : Prop :=
  420798 / 1000000 ≤ 1 / (1+x) ∧ 1 / (1+x) ≤ 420817 / 1000000 ∧
  579183 / 1000000 ≤ 1 / (1+y) ∧ 1 / (1+y) ≤ 579202 / 1000000 ∧
  579183 / 1000000 ≤ 1 / (1+z) ∧ 1 / (1+z) ≤ 579202 / 1000000

def RealLocal : Prop :=
  ∀ {H x y z}, Ordered H x y z → localBox x y z → Row.pole.wins H x y z

def Majorized (L : Line) (v x : ℝ) : Prop :=
  arctan x * (scale:ℝ) ≤ (L.c:ℝ) + (L.d:ℝ)*v

def RateBound : Prop :=
  ∀ {H x y z : ℝ} {neg : Bool} {f : Frame ℝ} {L : Lines} (r : Row),
    Represents f neg H x y z →
    Majorized L.x (f.x/f.w) x → Majorized L.y (f.y/f.w) y → Majorized L.z (f.z/f.w) z →
    r.score x y z * (scale:ℝ)^2 * f.w ≤ cost ik (rates r neg) L f

end Seven.Cert
