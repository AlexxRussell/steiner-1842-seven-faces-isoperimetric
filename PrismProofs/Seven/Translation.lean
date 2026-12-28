module

public import PrismProofs.Seven.Quantiles
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! The translations of all one-dimensional projections come from a
single vector, the displacement of the centroids. It suffices to use the
seven specified directions. This also works for redundant inequalities. -/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace Topology
noncomputable section
namespace Seven.Slices

variable {A B : Set Space} {u : Space} {c t : ℝ}

def moment (A : Set Space) : Space := ∫ x in A, x

theorem map_moment (hA : IsCompact A) (u : Space) (c : ℝ) :
    (∫ y : ℝ, y ∂(volume.restrict A).map (fun x : Space => ⟪u,x⟫_ℝ+c)) =
    ⟪u,moment A⟫_ℝ + vol3 A * c := by
  have hm : Measurable (fun x : Space => ⟪u,x⟫_ℝ+c) := by fun_prop
  have hi : IntegrableOn (fun x : Space => x) A volume :=
    continuous_id.continuousOn.integrableOn_compact hA
  have hj : IntegrableOn (fun x : Space => ⟪u,x⟫_ℝ) A volume :=
    (continuous_const.inner continuous_id).continuousOn.integrableOn_compact hA
  have hk : IntegrableOn (fun _ => c) A volume := integrableOn_const hA.measure_ne_top
  rw [integral_map (f:=fun y : ℝ => y) hm.aemeasurable measurable_id.aestronglyMeasurable,
    integral_add hj hk, setIntegral_const]
  exact congrArg (· + vol3 A * c) ((innerSL ℝ u).integral_comp_comm hi)

theorem offset (hA : IsCompact A) (hB : IsCompact B) (hp : 0 < vol3 A) (he : EqualSum A B)
    (hc : ∀ t, mass u A t = mass u B (t-c)) :
    c = ⟪u,(vol3 A)⁻¹ • (moment A - moment B)⟫_ℝ := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_ne_top
  have hm : (volume.restrict A).map (fun x : Space => ⟪u,x⟫_ℝ + (0:ℝ)) =
      (volume.restrict B).map (fun x : Space => ⟪u,x⟫_ℝ + c) := by
    apply Measure.ext_of_Iic
    intro s
    rw [map_Iic,map_Iic,sub_zero]
    apply (ENNReal.toReal_eq_toReal_iff' (compact hA u s).measure_ne_top
      (compact hB u (s-c)).measure_ne_top).mp
    exact cube_volume (hc s)
  have hr := map_moment hA u 0
  rw [hm,map_moment hB u c,← he.1,mul_zero,add_zero] at hr
  rw [real_inner_smul_right,inner_sub_right,← div_eq_inv_mul,eq_div_iff hp.ne']
  linarith only [hr]

theorem full_iff (hA : IsCompact A) (ha : Convex ℝ A) (hn : (interior A).Nonempty)
    (u : Space) (t : ℝ) :
    mass u A t = erosionRoot A ↔ ∀ x ∈ A, ⟪u,x⟫_ℝ ≤ t := by
  let U := {x : Space | ⟪u,x⟫_ℝ ≤ t}
  have hU : IsClosed U := isClosed_le (continuous_const.inner continuous_id) continuous_const
  constructor
  · intro h
    have hm : volume.real (A ∩ U) = volume.real A := cube_volume h
    have hh := measureReal_inter_add_sdiff (μ:=volume) hU.measurableSet hA.measure_ne_top
    rw [hm] at hh
    have hd : volume.real (A \ U) = 0 := by linarith only [hh]
    have hz := (measureReal_eq_zero_iff
      (show volume (A \ U) ≠ ⊤ from measure_ne_top_of_subset sdiff_subset hA.measure_ne_top)).mp hd
    have hi : interior A ⊆ U := by
      intro x hx
      by_contra he
      have hnh : A \ U ∈ 𝓝 x := inter_mem (mem_interior_iff_mem_nhds.mp hx)
        (hU.isOpen_compl.mem_nhds he)
      exact (Measure.measure_pos_of_mem_nhds volume hnh).ne' hz
    have hlo := closure_minimal hi hU
    rw [ha.closure_interior_eq_closure_of_nonempty_interior hn,hA.isClosed.closure_eq] at hlo
    exact fun _ h => hlo h
  · intro h
    have hm : below u A t = A := inter_eq_self_of_subset_left (fun x hx => h x hx)
    rw [mass,hm]

theorem translated_support (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B)
    (na : (interior A).Nonempty) (nb : (interior B).Nonempty)
    (he : EqualSum A B) (hp : 0 < vol3 A) (t : ℝ) :
    (∀ x ∈ A, ⟪u,x⟫_ℝ ≤ t) ↔
    ∀ y ∈ B, ⟪u,y⟫_ℝ ≤ t - ⟪u,(vol3 A)⁻¹ • (moment A - moment B)⟫_ℝ := by
  obtain ⟨c,hc⟩ := translated hu hA hB ha hb he hp
  rw [← full_iff hA ha na,← full_iff hB hb nb,← offset hA hB hp he hc,hc,roots_eq he]

end Seven.Slices

namespace Seven
open Slices

variable {p : Label → Space} {b d : Label → ℝ} {F : ℝ}

theorem equal_translate (hu : ∀ i, ⟪p i,p i⟫_ℝ = 1)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i)
    (hA : IsCompact (body p b)) (hB : IsCompact (body p d))
    (he : EqualSum (body p b) (body p d)) :
    ∃ v : Space, body p b = (fun y => y + v) '' body p d := by
  let v := (vol3 (body p b))⁻¹ • (moment (body p b) - moment (body p d))
  have h (i : Label) (t : ℝ) :
      (∀ x ∈ body p b, ⟪p i,x⟫_ℝ ≤ t) ↔ ∀ y ∈ body p d, ⟪p i,y⟫_ℝ ≤ t - ⟪p i,v⟫_ℝ :=
    translated_support (hu i) hA hB (body_convex p b) (body_convex p d)
      ⟨0,body_interior hb p⟩ ⟨0,body_interior hd p⟩ he (body_pos hb hA) t
  refine ⟨v,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨x-v,?_,sub_add_cancel _ _⟩
    intro i
    have ha : ∀ y ∈ body p d, ⟪p i,y⟫_ℝ ≤ (d i + ⟪p i,v⟫_ℝ) - ⟪p i,v⟫_ℝ := by
      rw [add_sub_cancel_right]
      exact fun _ hy => hy i
    rw [inner_sub_right,sub_le_iff_le_add]
    exact (h i _).mpr ha x hx
  · rintro _ ⟨y,hy,rfl⟩ i
    rw [inner_add_right,← le_sub_iff_add_le]
    exact (h i (b i)).mp (fun _ hx => hx i) y hy

theorem equality_tangent (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) (hQ : Normal p)
    (hF : hasArea p b F) (he : F^3 = 27 * vol3 (body p b)^2 * vol3 (cut p unitLevels)) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : Space, body p b = (fun y => y + v) '' (r • cut p unitLevels) := by
  obtain ⟨r,hr,heq⟩ := equal_sum hb hp hQ hF he
  have hr' : r • cut p unitLevels = body p (fun _ => r) := by
    change r • body p unitLevels = _
    rw [dilate_cut p unitLevels hr]
    simp [unitLevels]
  have hB : IsCompact (body p (fun _ => r)) := hr' ▸ hQ.compact.smul r
  refine ⟨r,hr,?_⟩
  rw [hr']
  exact equal_translate hQ.unit hb (fun _ => hr) hp hB heq

end Seven
