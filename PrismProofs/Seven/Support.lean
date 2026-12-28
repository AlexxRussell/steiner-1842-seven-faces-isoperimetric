module

public import PrismProofs.Seven.Reduction

@[expose] public section

/-! Seven half-spaces, after taking the origin in their common interior. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Pointwise
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {F : ℝ}

theorem body_closed (p : Label → Space) (b : Label → ℝ) :
    IsClosed (body p b) := by
  rw [body,ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem body_interior (hb : ∀ i, 0 < b i) (p : Label → Space) :
    (0 : Space) ∈ interior (body p b) := by
  rw [mem_interior_iff_mem_nhds]
  have hf : ∀ᶠ x : Space in 𝓝 0, ∀ i, ⟪p i,x⟫_ℝ < b i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun x : Space => ⟪p i,x⟫_ℝ) := continuous_const.inner continuous_id
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hb i))
  exact hf.mono fun _ hx i => (hx i).le

theorem body_pos (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) :
    0 < vol3 (body p b) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume
    (mem_interior_iff_mem_nhds.mp (body_interior hb p))).ne' hp.measure_ne_top

theorem normals (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) : Normal p := by
  have h (i : Label) : ⟪p i,p i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  refine ⟨h,?_,?_⟩
  · intro i j he
    have hh := real_inner_self_pos.mpr (sub_ne_zero.mpr (hi.ne he))
    rw [inner_sub_left,inner_sub_right,inner_sub_right,h,h,real_inner_comm (p i) (p j)] at hh
    linarith
  · obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
    apply (hp.smul (b j)⁻¹).of_isClosed_subset (body_closed p unitLevels)
    intro x hx
    refine ⟨b j • x,?_,inv_smul_smul₀ (hb j).ne' x⟩
    intro i
    rw [real_inner_smul_right]
    exact (mul_le_of_le_one_right (hb j).le (hx i)).trans (hj i (Finset.mem_univ i))

end Seven
