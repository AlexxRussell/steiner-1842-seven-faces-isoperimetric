module

public import PrismProofs.Seven.Base

@[expose] public section

/-! Weighted spherical corner estimates and signed dual charges. -/
noncomputable section
open Real
namespace Seven

def theta : ℝ := π/5
def tan5 : ℝ := Real.sqrt (5 - 2 * Real.sqrt 5)
def priceA : ℝ := 9 - 3 * Real.sqrt 5
def priceB : ℝ := 5 - Real.sqrt 5

def price (m : Bool) : ℝ := if m then 252/100 else 274/100
def bonus (m : Bool) : ℝ := if m then 321/1000 else 0
def high (m : Bool) : ℝ := if m then priceA else priceB
def firstCount (m : Bool) : ℕ := if m then 1 else 0

/-- A continuous alternative multiplier, in squared-distance coordinates. -/
def fee (D x : ℝ) : ℝ := 90 * D * x / max 90 (50 + (10*|x|+21)*D)
def charge (H x : ℝ) : ℝ := fee (H / (1+x^2)) x

def poleRow (x y z : ℝ) : ℝ :=
  3 * tan5 - 2 * theta * priceA - π * priceB +
    2 * priceB * arctan x + (priceA + priceB) * (arctan y + arctan z)

def markRow (i j k : Bool) (x y z : ℝ) : ℝ :=
  -(9936/1000) + bonus i + bonus j + bonus k +
    (price j + price k) * arctan x + (price i + price k) * arctan y +
    (price i + price j) * arctan z

def prismEq (x y z : ℝ) : Prop := x = 1 / tan5 ∧ y = tan5 ∧ z = tan5

/-- The ordered rows for a single triangle. H is the squared tangent radius. -/
def SortedBounds : Prop :=
  ∀ H x y z : ℝ, 0 < H → H = x*y+y*z+z*x-1 →
    z ≤ y → y ≤ x → 0 < y + z →
    let G := charge H x + charge H y + charge H z
    (poleRow x y z < G ∨ (poleRow x y z = G ∧ prismEq x y z)) ∧
    markRow false false false x y z < G ∧ markRow true false false x y z < G ∧
    markRow true true false x y z < G ∧ markRow true true true x y z < G

/-- All possible choices of distinguished corner and marked subset. -/
def LocalBounds : Prop :=
  ∀ H x y z : ℝ, 0 < H → H = x*y+y*z+z*x-1 →
    0 < x+y → 0 < y+z → 0 < z+x →
    let G := charge H x + charge H y + charge H z
    (poleRow x y z < G ∨ (poleRow x y z = G ∧ prismEq x y z)) ∧
    ∀ i j k, markRow i j k x y z < G

end Seven
