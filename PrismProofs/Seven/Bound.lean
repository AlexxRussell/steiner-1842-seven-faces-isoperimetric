module

public import PrismProofs.Seven.Support
public import PrismProofs.Seven.Summed

@[expose] public section

noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {F : ℝ}

theorem isoperimetric (H : LocalBounds) (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) (hF : hasArea p b F) :
    270 * Real.tan (Real.pi/5) * vol3 (body p b) ^ 2 ≤ F ^ 3 := by
  have hQ := normals hu hi hb hp
  have ht := tangent_volume H hQ
  rw [show Real.tan (Real.pi/5) = tan5 from Near.t_tan]
  calc
    _ = 27 * vol3 (body p b) ^ 2 * (10*tan5) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity)).trans (area_lower hb hp hQ hF)

theorem equality_reduction (H : LocalBounds) (hu : ∀ i, ‖p i‖ = 1)
    (hi : Function.Injective p) (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b))
    (hF : hasArea p b F) (he : F ^ 3 = 270 * Real.tan (Real.pi/5) * vol3 (body p b) ^ 2) :
    F ^ 3 = 27 * vol3 (body p b) ^ 2 * vol3 (cut p unitLevels) ∧
    vol3 (cut p unitLevels) = 10 * tan5 := by
  have hQ := normals hu hi hb hp
  have hl := area_lower hb hp hQ hF
  have ht := tangent_volume H hQ
  have hv := body_pos hb hp
  rw [show Real.tan (Real.pi/5) = tan5 from Near.t_tan] at he
  have hz : vol3 (cut p unitLevels) = 10*tan5 := by
    apply le_antisymm _ ht
    apply le_of_mul_le_mul_left _ (show 0 < 27 * vol3 (body p b)^2 by positivity)
    linarith only [he,hl]
  rw [hz]
  exact ⟨by linarith only [he],rfl⟩

end Seven
