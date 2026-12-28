module

public import PrismProofs.Seven.Belt
public import PrismProofs.Seven.DartFacts
public import PrismProofs.Seven.TetraVolume
public import PrismProofs.Seven.Erosion

@[expose] public section

/-! Volume of a closed triangular sector of the right prism of height two. -/
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Seven
open SweepChoices

private def slice : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2.1 ∈ Icc (-tan5*p.1) (tan5*p.1) ∧ p.2.2 ∈ Icc (-1) 1}

private theorem slice_measurable : MeasurableSet slice := by
  simp only [slice,mem_Icc,ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le
  all_goals fun_prop

private theorem sliced (x : ℝ) :
    volume (Prod.mk x ⁻¹' slice) =
      (Icc (0:ℝ) 1).indicator (fun t => ENNReal.ofReal ((4*tan5)*t)) x := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · have hs : Prod.mk x ⁻¹' slice = Icc (-tan5*x) (tan5*x) ×ˢ Icc (-1:ℝ) 1 := by
      ext p
      simp only [slice, mem_preimage, mem_ofPred_eq, hx, true_and, mem_prod]
    rw [hs,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      indicator_of_mem hx,← ENNReal.ofReal_mul (by nlinarith [mul_nonneg Near.t_pos.le hx.1])]
    congr 1
    ring
  · have hs : Prod.mk x ⁻¹' slice = ∅ := by
      ext p
      simp only [slice,mem_preimage,mem_ofPred_eq,hx,false_and,notMem_empty]
    rw [hs,measure_empty,indicator_of_notMem hx]

def sectorTemplate : Set (Fin 3 → ℝ) :=
  {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc (-tan5*p 0) (tan5*p 0) ∧ p 2 ∈ Icc (-1) 1}

private theorem template_compact : IsCompact sectorTemplate := by
  have hclosed : IsClosed sectorTemplate := by
    simp only [sectorTemplate,mem_Icc,ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le
    all_goals fun_prop
  refine (isCompact_Icc (a:=fun _ : Fin 3 => (-1:ℝ)) (b:=fun _ => 1)).of_isClosed_subset
    hclosed ?_
  rintro x ⟨⟨h0,h1⟩,⟨hm,hp⟩,hn,hq⟩
  have ht := mul_le_of_le_one_right Near.t_pos.le h1
  rw [neg_mul] at hm
  constructor <;> intro i <;> fin_cases i <;>
    simp only [Fin.isValue,Fin.reduceFinMk] <;> linarith [Near.t_range.2]

private theorem template_volume : volume sectorTemplate = ENNReal.ofReal (2*tan5) := by
  have hp : MeasurePreserving (fun u : Fin 3 → ℝ => (u 0, u 1, u 2)) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hc : Continuous (fun t : ℝ => (4*tan5)*t) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => (4*tan5)*t) (Icc 0 1) volume := hc.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun t => (4*tan5)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) Near.t_pos.le) ht.1
  have hs : (∫ t in Icc (0:ℝ) 1, (4*tan5)*t) = 2*tan5 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,integral_id]
    ring
  calc
    volume sectorTemplate = volume slice := hp.measure_preimage slice_measurable.nullMeasurableSet
    _ = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' slice) := Measure.prod_apply slice_measurable
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((4*tan5)*t) := by
      simp_rw [sliced]
      exact lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (2*tan5) := by rw [← ofReal_integral_eq_lintegral_ofReal hi hn,hs]

def sector (z e : Space) : Set Space :=
  WithLp.ofLp ⁻¹' (tetMap e (tangent z e) z '' sectorTemplate)

theorem sector_compact (z e : Space) : IsCompact (sector z e) := by
  let K := tetMap e (tangent z e) z '' sectorTemplate
  have h : IsCompact K := template_compact.image (tetMap _ _ _).continuous_of_finiteDimensional
  have he : sector z e = WithLp.toLp 2 '' K := by
    ext x
    constructor
    · exact fun hx => ⟨x.ofLp,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

theorem sector_volume {z e : Space} (h : Axes z e) :
    vol3 (sector z e) = 2*tan5 := by
  have hm := (template_compact.image
    (tetMap e (tangent z e) z).continuous_of_finiteDimensional).measurableSet
  have hd : Matrix.det (Matrix.of ![e.ofLp,(tangent z e).ofLp,z.ofLp]) = 1 := by
    change det e (tangent z e) z = 1
    rw [det_cyc z e (tangent z e),det_last,h.ww]
  rw [vol3,sector,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet,
    Measure.addHaar_image_linearMap,tetMap,Matrix.det_mulVecLin,Matrix.det_transpose,hd,
    abs_one,ENNReal.ofReal_one,one_mul,template_volume,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) Near.t_pos.le)]

theorem in_sector {x z e : Space} (h : Axes z e)
    (h₀ : ⟪e,x⟫_ℝ ∈ Icc (0:ℝ) 1)
    (h₁ : ⟪tangent z e,x⟫_ℝ ∈ Icc (-tan5*⟪e,x⟫_ℝ) (tan5*⟪e,x⟫_ℝ))
    (h₂ : ⟪z,x⟫_ℝ ∈ Icc (-1:ℝ) 1) : x ∈ sector z e := by
  refine ⟨![⟪e,x⟫_ℝ,⟪tangent z e,x⟫_ℝ,⟪z,x⟫_ℝ],⟨h₀,h₁,h₂⟩,?_⟩
  rw [tetMap_apply]
  exact congrArg WithLp.ofLp (h.decomp x).symm

end Seven
