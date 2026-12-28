module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-! Plane intersections and signed corner coordinates in three dimensions. -/

open scoped InnerProductSpace
open Finset
noncomputable section
namespace Seven

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 7
abbrev Triple := Finset Label

def det (p q r : Space) : ℝ := Matrix.det ![p.ofLp, q.ofLp, r.ofLp]

def cut (p : Label → Space) (b : Label → ℝ) : Set Space :=
  {v | ∀ i, ⟪p i,v⟫_ℝ ≤ b i}

def hit (p : Label → Space) (b : Label → ℝ) (s : Triple) (v : Space) : Prop :=
  v ∈ cut p b ∧ ∀ i ∈ s, ⟪p i,v⟫_ℝ = b i

def onThree (p : Label → Space) (b : Label → ℝ) (s : Triple) : Prop :=
  s.card = 3 ∧ ∃ v, hit p b s v

def cells (p : Label → Space) (b : Label → ℝ) : Finset Triple := by
  classical
  exact univ.filter (onThree p b)

@[simp]
theorem mem_cells {p b s} : s ∈ cells p b ↔ onThree p b s := by
  classical
  simp [cells]

def unitLevels : Label → ℝ := fun _ => 1

structure Normal (p : Label → Space) : Prop where
  unit : ∀ i, ⟪p i,p i⟫_ℝ = 1
  sep : ∀ i j, i ≠ j → ⟪p i,p j⟫_ℝ < 1
  compact : IsCompact (cut p unitLevels)

structure SimpleCut (p : Label → Space) (b : Label → ℝ) : Prop extends Normal p where
  pos : ∀ i, 0 < b i
  bounded : IsCompact (cut p b)
  exposed : ∀ i j, i ≠ j → ⟪p j, b i • p i⟫_ℝ < b j
  exactThree : ∀ (s : Triple) (v : Space), s.card = 3 → hit p b s v → ∀ l, ⟪p l,v⟫_ℝ = b l → l ∈ s
  regular : ∀ i j k, ({i,j,k} : Triple) ∈ cells p b → det (p i) (p j) (p k) ≠ 0
  lift : ∀ s ∈ cells p b, s ∈ cells p unitLevels

/-- Signed ratio of the dual offset to the distance of the tangent line. -/
def ratio (p q v : Space) : ℝ := det p q v / (1 - ⟪p,q⟫_ℝ)
def dsq (p q : Space) : ℝ := (1 - ⟪p,q⟫_ℝ) / (1 + ⟪p,q⟫_ℝ)
def hs (v : Space) : ℝ := ⟪v,v⟫_ℝ - 1

def turn (p q r v : Space) : ℝ :=
  Real.arctan (ratio p q v) + Real.arctan (ratio r p v)

structure Corner (p q r v : Space) : Prop where
  pp : ⟪p,p⟫_ℝ = 1
  qq : ⟪q,q⟫_ℝ = 1
  rr : ⟪r,r⟫_ℝ = 1
  pq : ⟪p,q⟫_ℝ < 1
  qr : ⟪q,r⟫_ℝ < 1
  rp : ⟪r,p⟫_ℝ < 1
  pv : ⟪p,v⟫_ℝ = 1
  qv : ⟪q,v⟫_ℝ = 1
  rv : ⟪r,v⟫_ℝ = 1
  orient : 0 < det p q r

end Seven
