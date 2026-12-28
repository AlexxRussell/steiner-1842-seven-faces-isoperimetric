module

public import PrismProofs.Seven.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Planar Lebesgue area in the orthogonal complement of a unit normal.
Coordinates in this plane, together with signed height, preserve volume. -/
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Seven

abbrev Plane (u : Space) := ↥(ℝ ∙ u)ᗮ

/-- The face on the supporting plane, expressed in orthonormal coordinates
intrinsic to that plane. The set is empty if this plane misses the body. -/
def face (p : Label → Space) (b : Label → ℝ) (i : Label) : Set (Plane (p i)) :=
  {y | b i • p i + (y : Space) ∈ body p b}

/-- Total planar area, with lower dimensional contributions counted as zero. -/
def facetArea (p : Label → Space) (b : Label → ℝ) : ℝ :=
  ∑ i, (volume (face p b i)).toReal

namespace Faces

variable {u : Space} {p : Label → Space} {b : Label → ℝ} {t d : ℝ}

theorem normal_zero (y : Plane u) : ⟪u,(y : Space)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property

theorem normal_dot (hu : ‖u‖ = 1) (r : ℝ) (y : Plane u) :
    ⟪u,r • u + (y : Space)⟫_ℝ = r := by
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,normal_zero]
  ring

def coords (hu : ‖u‖ = 1) : (ℝ × Plane u) ≃ᵐ Space :=
  ((LinearIsometryEquiv.toSpanUnitSingleton u hu (𝕜:=ℝ)).toMeasurableEquiv.prodCongr
    (MeasurableEquiv.refl (Plane u))).trans
  ((MeasurableEquiv.toLp 2 _).trans
    (ℝ ∙ u).orthogonalDecomposition.symm.toMeasurableEquiv)

theorem coords_apply (hu : ‖u‖ = 1) (r : ℝ) (y : Plane u) :
    coords hu (r,y) = r • u + (y : Space) := rfl

theorem coords_preserves (hu : ‖u‖ = 1) : MeasurePreserving (coords hu) :=
  (ℝ ∙ u).orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp _ _).comp
      ((LinearIsometryEquiv.toSpanUnitSingleton u hu (𝕜:=ℝ)).measurePreserving.prod
        (MeasurePreserving.id (volume : Measure (Plane u)))))

theorem face_finite (hp : IsCompact (body p b)) (i : Label) :
    volume (face p b i) ≠ ∞ := by
  let g := (ℝ ∙ p i)ᗮ.orthogonalProjectionOnto
  have hc : Continuous (fun x : Space => g (x-b i • p i)) :=
    g.continuous.comp (continuous_id.sub continuous_const)
  refine ne_of_lt ((measure_mono ?_).trans_lt (hp.image hc).measure_lt_top)
  intro y hy
  refine ⟨b i • p i + (y : Space),hy,?_⟩
  dsimp only [g]
  rw [add_sub_cancel_left,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

def trimmed (p : Label → Space) (b : Label → ℝ) (i : Label) (d : ℝ) :
    Set (Plane (p i)) :=
  {y | ∀ j, j ≠ i → ⟪p j,b i • p i + (y : Space)⟫_ℝ < b j - 2*d}

theorem trimmed_open (p : Label → Space) (b : Label → ℝ) (i : Label) (d : ℝ) :
    IsOpen (trimmed p b i d) := by
  simp only [trimmed,ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  apply isOpen_lt <;> fun_prop

theorem trimmed_mono (p : Label → Space) (b : Label → ℝ) (i : Label) :
    Antitone (trimmed p b i) := by
  intro x y h v hv j hj
  exact (hv j hj).trans_le (by linarith)

theorem trimmed_subset (hu : ∀ i, ‖p i‖ = 1) (hd : 0 ≤ d) (i : Label) :
    trimmed p b i d ⊆ face p b i := by
  intro y hy j
  by_cases hj : j = i
  · subst j; exact (normal_dot (hu i) (b i) y).le
  exact (hy j hj).le.trans (by linarith)

def column (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (i : Label) (t d : ℝ) : Set Space :=
  coords (hu i) '' (Ioo (b i - t) (b i) ×ˢ trimmed p b i d)

theorem column_measurable (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (i : Label) (t d : ℝ) :
    MeasurableSet (column hu b i t d) :=
  (coords (hu i)).measurableSet_image.mpr
    (measurableSet_Ioo.prod (trimmed_open p b i d).measurableSet)

theorem column_volume (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (i : Label) (t d : ℝ) :
    volume (column hu b i t d) = ENNReal.ofReal t * volume (trimmed p b i d) := by
  rw [← (coords_preserves (hu i)).measure_preimage_equiv, column,
    Set.preimage_image_eq _ (coords (hu i)).injective,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,sub_sub_cancel]

end Faces
end Seven
