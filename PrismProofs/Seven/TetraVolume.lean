module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lebesgue volume of an open tetrahedron

Order three coordinates in the open unit cube, slice at the middle coordinate,
and take successive differences to obtain the standard simplex. Both that
change of coordinates and the map from the simplex to the tetrahedron use
the image formula for linear maps, which also handles singular matrices.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Seven

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Strict barycentric combinations of the origin and the three given vectors. -/
def openTet (a b c : V3) : Set V3 :=
  {p | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z < 1 ∧
    p = x • a + y • b + z • c}

private def tetSlices : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.2.1 ∈ Ioo 0 p.1 ∧ p.2.2 ∈ Ioo p.1 1}

private theorem tetSlices_measurable : MeasurableSet tetSlices := by
  simp only [tetSlices, mem_Ioo, ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt
  all_goals fun_prop

private theorem tetSlices_section (t : ℝ) :
    volume (Prod.mk t ⁻¹' tetSlices) =
      (Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (u * (1 - u))) t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have h : Prod.mk t ⁻¹' tetSlices = Ioo (0 : ℝ) t ×ˢ Ioo t 1 := by
      ext p
      simp only [tetSlices, mem_preimage, mem_ofPred_eq, ht, true_and, mem_prod]
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      sub_zero, indicator_of_mem ht, ENNReal.ofReal_mul ht.1.le]
  · have h : Prod.mk t ⁻¹' tetSlices = ∅ := by
      ext p
      simp only [tetSlices, mem_preimage, mem_ofPred_eq, ht, false_and, notMem_empty]
    rw [h, measure_empty, indicator_of_notMem ht]

private theorem tetSlices_integral :
    (∫ t in Ioo (0 : ℝ) 1, t * (1 - t)) = 1 / 6 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h : (fun t : ℝ => t * (1 - t)) = (fun t => t - t ^ 2) := by
    funext t
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hp : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [h, intervalIntegral.integral_sub hi hp, integral_id, integral_pow]
  norm_num

private def tetOrdered : Set (Fin 3 → ℝ) :=
  {u | u 1 ∈ Ioo 0 1 ∧ u 0 ∈ Ioo 0 (u 1) ∧ u 2 ∈ Ioo (u 1) 1}

private theorem volume_tetOrdered : volume tetOrdered = ENNReal.ofReal (1 / 6) := by
  have hp : MeasurePreserving (fun u : Fin 3 → ℝ => (u 1, u 0, u 2)) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)
  have hc : Continuous (fun t : ℝ => t * (1 - t)) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => t * (1 - t)) (Ioo 0 1) volume :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t => t * (1 - t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
  calc
    volume tetOrdered = volume tetSlices := hp.measure_preimage tetSlices_measurable.nullMeasurableSet
    _ = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' tetSlices) := Measure.prod_apply tetSlices_measurable
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (1 - t)) := by
      simp_rw [tetSlices_section]
      exact lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (1 / 6) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, tetSlices_integral]

/-- The standard open simplex in real coordinates. -/
def openStdTet : Set (Fin 3 → ℝ) :=
  {u | 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ u 0 + u 1 + u 2 < 1}

/-- The inverse change of variables takes partial sums of the coordinates. -/
private noncomputable def tetDiff : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -1, 1, 0; 0, -1, 1]

private theorem tetDiff_apply (u : Fin 3 → ℝ) :
    Matrix.mulVecLin tetDiff u = ![u 0, u 1 - u 0, u 2 - u 1] := by
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  fin_cases i <;> simp [tetDiff] <;> ring

private theorem tetDiff_image : Matrix.mulVecLin tetDiff '' tetOrdered = openStdTet := by
  ext u
  constructor
  · rintro ⟨v, ⟨_, h01, h12⟩, rfl⟩
    rw [tetDiff_apply]
    change 0 < v 0 ∧ 0 < v 1 - v 0 ∧ 0 < v 2 - v 1 ∧ v 0 + (v 1 - v 0) + (v 2 - v 1) < 1
    refine ⟨h01.1, sub_pos.mpr h01.2, sub_pos.mpr h12.1, ?_⟩
    linarith [h12.2]
  · rintro ⟨hx, hy, hz, hsum⟩
    refine ⟨![u 0, u 0 + u 1, u 0 + u 1 + u 2], ?_, ?_⟩
    · change (0 < u 0 + u 1 ∧ u 0 + u 1 < 1) ∧
        (0 < u 0 ∧ u 0 < u 0 + u 1) ∧ (u 0 + u 1 < u 0 + u 1 + u 2 ∧ u 0 + u 1 + u 2 < 1)
      exact ⟨⟨add_pos hx hy, by linarith⟩, ⟨hx, lt_add_of_pos_right _ hy⟩,
        lt_add_of_pos_right _ hz, hsum⟩
    · rw [tetDiff_apply]
      funext i
      fin_cases i <;> simp

theorem volume_openStdTet : volume openStdTet = ENNReal.ofReal (1 / 6) := by
  have hd : tetDiff.det = 1 := by
    rw [Matrix.det_fin_three]
    change (1 : ℝ) * 1 * 1 - 1 * 0 * (-1) - 0 * (-1) * 1 + 0 * 0 * 0 +
      0 * (-1) * (-1) - 0 * 1 * 0 = 1
    norm_num
  rw [← tetDiff_image, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, hd,
    abs_one, ENNReal.ofReal_one, one_mul, volume_tetOrdered]

private theorem openStdTet_sigmaCompact : IsSigmaCompact openStdTet := by
  have ho : IsOpen openStdTet := by
    simp only [openStdTet, ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop
  let := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

noncomputable def tetMap (a b c : V3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.mulVecLin (Matrix.transpose (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]))

theorem tetMap_apply (a b c : V3) (u : Fin 3 → ℝ) :
    tetMap a b c u = (u 0 • a + u 1 • b + u 2 • c).ofLp := by
  rw [tetMap, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  funext i
  exact Fin.sum_univ_three (fun j => u j * ![a.ofLp, b.ofLp, c.ofLp] j i)

private theorem openTet_preimage (a b c : V3) :
    openTet a b c = WithLp.ofLp ⁻¹' (tetMap a b c '' openStdTet) := by
  ext p
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hs, rfl⟩
    exact ⟨![x, y, z], ⟨hx, hy, hz, hs⟩, tetMap_apply a b c _⟩
  · rintro ⟨u, ⟨hx, hy, hz, hs⟩, hu⟩
    rw [tetMap_apply] at hu
    exact ⟨u 0, u 1, u 2, hx, hy, hz, hs, WithLp.ofLp_injective 2 hu.symm⟩

private theorem tetMap_image_measurable (a b c : V3) :
    MeasurableSet (tetMap a b c '' openStdTet) := by
  obtain ⟨K, hK, h⟩ := openStdTet_sigmaCompact.image (tetMap a b c).continuous_of_finiteDimensional
  rw [← h]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Measurability also holds when the three vectors are linearly dependent. -/
theorem measurableSet_openTet (a b c : V3) : MeasurableSet (openTet a b c) := by
  rw [openTet_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable (tetMap_image_measurable a b c)

/-- Lebesgue measure before taking the real value. -/
theorem volume_openTet_ennreal (a b c : V3) :
    volume (openTet a b c) = ENNReal.ofReal (|Matrix.det ![a.ofLp, b.ofLp, c.ofLp]| / 6) := by
  change volume (openTet a b c) =
    ENNReal.ofReal (|Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp])| / 6)
  rw [openTet_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (tetMap_image_measurable a b c).nullMeasurableSet, Measure.addHaar_image_linearMap,
    tetMap, Matrix.det_mulVecLin, Matrix.det_transpose, volume_openStdTet,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

/-- The absolute row determinant gives six times the volume, including at determinant zero. -/
theorem volume_openTet (a b c : V3) :
    (volume (openTet a b c)).toReal = |Matrix.det ![a.ofLp, b.ofLp, c.ofLp]| / 6 := by
  rw [volume_openTet_ennreal, ENNReal.toReal_ofReal (by positivity)]

end Seven
