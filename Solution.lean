module

public import PrismProofs

@[expose] public section

noncomputable section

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
  intro p b hu hi K hc hn
  have h := Seven.planar_seven_faces p b hu hi hc hn
  refine ⟨h.1,h.2.trans ?_⟩
  constructor
  · rintro ⟨c,z,e,r,hr,hax,he⟩
    exact ⟨c,z,e,r,hr,hax.zz,hax.ee,hax.ze,he⟩
  · rintro ⟨c,z,e,r,hr,hz,he,ho,hh⟩
    exact ⟨c,z,e,r,hr,⟨hz,he,ho⟩,hh⟩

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
  obtain ⟨P, ⟨hc, hn, p, b, hu, hi, hk, hfaces⟩, hprism, harea, _⟩ :=
    Seven.steiner_seven_facets F hF
  subst P
  have hsum : Seven.facetArea p b = F :=
    (Seven.surface_eq_facetArea hu hi hc hn).symm.trans harea
  have heq := (Seven.planar_seven_faces p b hu hi hc hn).2.mpr hprism
  rw [hsum] at heq
  exact ⟨p, b, hu, hi, hc, hn, hfaces, hsum, heq⟩

#print axioms steiner_full
#print axioms steiner_attainment
