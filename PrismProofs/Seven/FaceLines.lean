module

public import PrismProofs.Seven.FaceCoords
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Edges carry no planar area. Trimming the faces by a uniformly
vanishing amount recovers their whole area. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology
noncomputable section
namespace Seven.Faces

variable {p : Label → Space} {b : Label → ℝ} {i j : Label}

theorem distinct_dot (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hne : j ≠ i) : ⟪p j,p i⟫_ℝ < 1 := by
  have hh := real_inner_self_pos.mpr (sub_ne_zero.mpr (hi.ne hne))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hu,hu,real_inner_comm (p j) (p i)] at hh
  linarith

theorem strict_point (hu : ∀ i, ‖p i‖ = 1) (h : (interior (body p b)).Nonempty) :
    ∃ x : Space, ∀ i, ⟪p i,x⟫_ℝ < b i := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x,fun i => ?_⟩
  have hy : x + (ε/2) • p i ∈ ball x ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,Real.norm_eq_abs,
      abs_of_pos (half_pos hε),mul_one]
    exact half_lt_self hε
  have hm := he hy i
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hm
  linarith

theorem line_null (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (h : (interior (body p b)).Nonempty) (hne : j ≠ i) :
    volume {y : Plane (p i) | ⟪p j,b i • p i + (y : Space)⟫_ℝ = b j} = 0 := by
  let H : AffineSubspace ℝ (Plane (p i)) := {
    carrier := {y | ⟪p j,b i • p i + (y : Space)⟫_ℝ = b j}
    smul_vsub_vadd_mem' := by
      intro r x y z hx hy hz
      change ⟪p j,b i • p i + (x : Space)⟫_ℝ = b j at hx
      change ⟪p j,b i • p i + (y : Space)⟫_ℝ = b j at hy
      change ⟪p j,b i • p i + (z : Space)⟫_ℝ = b j at hz
      change ⟪p j,b i • p i + (r • ((x : Space)-(y : Space))+(z : Space))⟫_ℝ = b j
      simp only [inner_add_right,real_inner_smul_right,inner_sub_right] at *
      linear_combination r*hx-r*hy+hz }
  apply Measure.addHaar_affineSubspace volume H
  intro he
  have every (x : Space) :
      ⟪p j,x⟫_ℝ + (b i - ⟪p i,x⟫_ℝ)*⟪p j,p i⟫_ℝ = b j := by
    let y : Plane (p i) := ⟨x - ⟪p i,x⟫_ℝ • p i, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
      ring⟩
    have hy : y ∈ H := by rw [he]; trivial
    change ⟪p j,b i • p i + (x - ⟪p i,x⟫_ℝ • p i)⟫_ℝ = b j at hy
    rw [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hy
    linarith only [hy]
  have h0 := every 0
  have hj := every (p j)
  rw [inner_zero_right,inner_zero_right] at h0
  rw [real_inner_self_eq_norm_sq,hu,real_inner_comm (p j) (p i)] at hj
  obtain ⟨x,hx⟩ := strict_point hu h
  have hc : 0 < ⟪p j,p i⟫_ℝ := by
    by_contra! hn
    have ha := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx i).le) hn
    linarith only [every x,ha,hx j]
  have hl := mul_pos (sub_pos.mpr (distinct_dot hu hi hne)) (add_pos zero_lt_one hc)
  linarith only [hl,h0,hj]

theorem trimmed_full (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (h : (interior (body p b)).Nonempty) (i : Label) :
    volume (trimmed p b i 0) = volume (face p b i) := by
  apply measure_congr
  have ha : ∀ᵐ y : Plane (p i), ∀ j, j ≠ i →
      ⟪p j,b i • p i + (y : Space)⟫_ℝ ≠ b j := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j = i
    · exact ae_of_all _ fun _ hn => (hn hj).elim
    have he : ∀ᵐ y : Plane (p i), ⟪p j,b i • p i + (y : Space)⟫_ℝ ≠ b j := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using line_null hu hi h hj
    exact he.mono fun _ hy _ => hy
  filter_upwards [ha] with y hy
  refine ⟨fun hm => trimmed_subset hu le_rfl i hm,fun hm j hj => ?_⟩
  simpa using lt_of_le_of_ne (hm j) (hy j hj)

def width (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_zero : Tendsto width atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall width_pos⟩

theorem all_trimmed (p : Label → Space) (b : Label → ℝ) (i : Label) :
    (⋃ n : ℕ, trimmed p b i (width n)) = trimmed p b i 0 := by
  apply Subset.antisymm
  · exact iUnion_subset fun n => trimmed_mono p b i (width_pos n).le
  intro y hy
  have hl : ∀ᶠ n in atTop, ∀ j, j ≠ i →
      ⟪p j,b i • p i + (y : Space)⟫_ℝ < b j - 2*width n := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    have ht : Tendsto (fun n => b j - 2*width n) atTop (𝓝 (b j - 2*0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp width_zero).1)
    exact (ht.eventually (lt_mem_nhds (hy j hj))).mono fun _ h _ => h
  obtain ⟨n,hn⟩ := hl.exists
  exact mem_iUnion.mpr ⟨n,hn⟩

theorem trimmed_limit (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (h : (interior (body p b)).Nonempty) (hp : IsCompact (body p b)) (i : Label) :
    Tendsto (fun n => (volume (trimmed p b i (width n))).toReal) atTop
      (𝓝 (volume (face p b i)).toReal) := by
  have hm : Monotone (fun n => trimmed p b i (width n)) := by
    intro n m hnm
    apply trimmed_mono
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have ht := tendsto_measure_iUnion_atTop (μ:=volume) hm
  rw [all_trimmed,trimmed_full hu hi h] at ht
  exact (ENNReal.tendsto_toReal (face_finite hp i)).comp ht

end Seven.Faces
