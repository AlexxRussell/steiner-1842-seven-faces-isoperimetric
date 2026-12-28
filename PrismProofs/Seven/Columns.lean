module

public import PrismProofs.Seven.FaceCoords
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! The inner boundary layer is covered by full columns over the faces.
The columns over their trimmed interiors lie in that layer and are disjoint. -/
open Set MeasureTheory
open scoped ENNReal InnerProductSpace Function
noncomputable section
namespace Seven.Faces

variable {p : Label → Space} {b : Label → ℝ} {t : ℝ}

def skin (p : Label → Space) (b : Label → ℝ) (t : ℝ) :=
  body p b \ body p (fun i => b i - t)

def full (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (i : Label) (t : ℝ) : Set Space :=
  coords (hu i) '' (Ioc (b i-t) (b i) ×ˢ face p b i)

theorem full_volume (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (i : Label) (t : ℝ) :
    volume (full hu b i t) = ENNReal.ofReal t * volume (face p b i) := by
  rw [← (coords_preserves (hu i)).measure_preimage_equiv,full,
    Set.preimage_image_eq _ (coords (hu i)).injective,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,sub_sub_cancel]

theorem covered (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (t : ℝ) :
    skin p b t ⊆ ⋃ i, full hu b i t := by
  rintro x ⟨hx,hn⟩
  obtain ⟨i,_,hm⟩ := Finset.univ.exists_min_image
    (fun i => b i - ⟪p i,x⟫_ℝ) Finset.univ_nonempty
  have ht : b i - t < ⟪p i,x⟫_ℝ := by
    by_contra! he
    apply hn
    intro j
    linarith only [he,hm j (Finset.mem_univ j)]
  obtain ⟨⟨r,y⟩,rfl⟩ := (coords (hu i)).surjective x
  rw [coords_apply,normal_dot (hu i)] at ht
  have hr := hx i
  rw [coords_apply,normal_dot (hu i)] at hr
  refine mem_iUnion.mpr ⟨i,⟨(r,y),⟨⟨ht,hr⟩,?_⟩,rfl⟩⟩
  intro j
  have hj := hm j (Finset.mem_univ j)
  have hl := real_inner_le_norm (p j) (p i)
  rw [hu,hu,one_mul] at hl
  rw [coords_apply,normal_dot (hu i),inner_add_right,real_inner_smul_right] at hj
  rw [inner_add_right,real_inner_smul_right]
  linarith only [hj,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]

theorem skin_upper (hu : ∀ i, ‖p i‖ = 1) (hp : IsCompact (body p b)) (ht : 0 < t) :
    vol3 (skin p b t) ≤ t * facetArea p b := by
  have hm := (measure_mono (μ:=volume) (covered hu b t)).trans (measure_iUnion_le _)
  rw [tsum_fintype] at hm
  have hf (i : Label) (_ : i ∈ Finset.univ) : volume (full hu b i t) ≠ ∞ := by
    rw [full_volume]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (face_finite hp i)
  apply (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr (fun i hi => (hf i hi).lt_top)).ne hm).trans_eq
  rw [ENNReal.toReal_sum hf,facetArea,Finset.mul_sum]
  simp_rw [full_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le]

theorem unique_min (hu : ∀ i, ‖p i‖ = 1) {i : Label} {x : Space}
    (hx : x ∈ column hu b i t t) :
    b i - ⟪p i,x⟫_ℝ ∈ Ioo 0 t ∧
    ∀ j, j ≠ i → b i - ⟪p i,x⟫_ℝ < b j - ⟪p j,x⟫_ℝ := by
  obtain ⟨⟨r,y⟩,⟨⟨hl,hr⟩,hy⟩,rfl⟩ := hx
  change b i - t < r at hl
  change r < b i at hr
  rw [coords_apply,normal_dot (hu i)]
  refine ⟨⟨sub_pos.mpr hr,by linarith⟩,?_⟩
  intro j hji
  have hh := hy j hji
  have hm := real_inner_le_norm (p j) (-(p i))
  rw [norm_neg,hu,hu,inner_neg_right,one_mul] at hm
  rw [inner_add_right,real_inner_smul_right] at hh ⊢
  linarith only [hh,hl,mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hm)]

theorem inside (hu : ∀ i, ‖p i‖ = 1) (b : Label → ℝ) (t : ℝ) (i : Label) :
    column hu b i t t ⊆ skin p b t := by
  intro x hx
  obtain ⟨⟨hl,hr⟩,hm⟩ := unique_min hu hx
  constructor
  · intro j
    by_cases hj : j = i
    · subst j;linarith only [hl]
    linarith only [hl,hm j hj]
  · intro hy
    linarith only [hr,hy i]

theorem skin_lower (hu : ∀ i, ‖p i‖ = 1) (hp : IsCompact (body p b)) (ht : 0 < t) :
    t * (∑ i, (volume (trimmed p b i t)).toReal) ≤ vol3 (skin p b t) := by
  let f := fun i => column hu b i t t
  have hd : Pairwise (Disjoint on f) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact ((unique_min hu hx).2 j hij.symm).not_ge ((unique_min hu hy).2 i hij).le
  have hf : volume (skin p b t) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hp.measure_ne_top
  have h := measureReal_mono (iUnion_subset (inside hu b t)) hf
  rw [measureReal_iUnion_fintype hd (fun i => column_measurable hu b i t t)
    (fun i => measure_ne_top_of_subset (inside hu b t i) hf)] at h
  rw [Finset.mul_sum]
  apply le_trans _ h
  exact le_of_eq (by simp only [f,measureReal_def,column_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le])

theorem skin_volume (hu : ∀ i, ‖p i‖ = 1) (hp : IsCompact (body p b)) (ht : 0 < t) :
    vol3 (skin p b t) = vol3 (body p b) - vol3 (erosion (body p b) t) := by
  have he : erosion (body p b) t = body p (fun i => b i - t) :=
    (erosion_eq_closedBall_centres hu b ht.le).symm
  rw [he]
  exact measureReal_sdiff (erosion_subset p b ht.le) (body_closed p _).measurableSet hp.measure_ne_top

end Seven.Faces
