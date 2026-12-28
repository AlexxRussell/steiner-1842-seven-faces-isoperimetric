module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# The isoperimetric problem for seven faces

Seven distinct unit normals and seven levels describe a convex body K in
Euclidean three-space. V is its Lebesgue volume. Translate each section
of a bounding plane into the corresponding orthogonal complement and
sum the planar Lebesgue areas to obtain F. A redundant plane may contribute
zero. The second theorem requires every plane to contribute a genuine face.
-/

noncomputable section

/-- The sharp bound holds without an incidence assumption. Equality
characterizes the right regular pentagonal prism with apothem r and
height 2r, allowing arbitrary position, orientation and positive scale. -/
theorem steiner_full :
    ∀ (p : Fin 7 → EuclideanSpace ℝ (Fin 3)) (b : Fin 7 → ℝ),
    (∀ i, ‖p i‖ = 1) → Function.Injective p →
    let K := {x : EuclideanSpace ℝ (Fin 3) | ∀ i, inner ℝ (p i) x ≤ b i}
    IsCompact K → (interior K).Nonempty →
    let V := (MeasureTheory.volume K).toReal
    let F := ∑ i, (MeasureTheory.volume
      {y : ↥(Submodule.orthogonal (Submodule.span ℝ {p i})) |
        b i • p i + (y : EuclideanSpace ℝ (Fin 3)) ∈ K}).toReal
    270 * Real.tan (Real.pi / 5) * V ^ 2 ≤ F ^ 3 ∧
    (F ^ 3 = 270 * Real.tan (Real.pi / 5) * V ^ 2 ↔
      ∃ (c z e : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        0 < r ∧ inner ℝ z z = 1 ∧ inner ℝ e e = 1 ∧ inner ℝ z e = 0 ∧
        let f : EuclideanSpace ℝ (Fin 3) :=
          WithLp.toLp 2 (crossProduct z.ofLp e.ofLp)
        K = {x | |inner ℝ z (x-c)| ≤ r ∧ ∀ k : ℕ, k < 5 →
          let θ := k * (2 * (Real.pi / 5))
          inner ℝ (Real.cos θ • e + Real.sin θ • f) (x-c) ≤ r}) := by
  sorry

/-- For each prescribed positive area F the bound is attained by a
compact body with interior and seven positive-area faces. -/
theorem steiner_attainment (F : ℝ) (hF : 0 < F) :
    ∃ (p : Fin 7 → EuclideanSpace ℝ (Fin 3)) (b : Fin 7 → ℝ),
      (∀ i, ‖p i‖ = 1) ∧ Function.Injective p ∧
      let K := {x : EuclideanSpace ℝ (Fin 3) | ∀ i, inner ℝ (p i) x ≤ b i}
      let A := fun i => MeasureTheory.volume
        {y : ↥(Submodule.orthogonal (Submodule.span ℝ {p i})) |
          b i • p i + (y : EuclideanSpace ℝ (Fin 3)) ∈ K}
      IsCompact K ∧ (interior K).Nonempty ∧ (∀ i, 0 < A i) ∧
      (∑ i, (A i).toReal) = F ∧
      F ^ 3 = 270 * Real.tan (Real.pi / 5) * (MeasureTheory.volume K).toReal ^ 2 := by
  sorry
