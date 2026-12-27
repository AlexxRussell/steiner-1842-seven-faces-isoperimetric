import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seven supporting half-spaces and inner parallel volume

The Brunn–Minkowski inequality in dimension three is passed as a hypothesis.
For unit normals, subtracting the same distance from the seven support bounds
gives the inner parallel body. The volume argument also works for general normals.
-/

open MeasureTheory Set Filter
open scoped Pointwise Topology InnerProductSpace

noncomputable section
namespace Seven

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Intersection of the seven closed half-spaces. -/
def body (u : Fin 7 → V3) (b : Fin 7 → ℝ) : Set V3 :=
  {x | ∀ i, ⟪u i, x⟫_ℝ ≤ b i}

/-- Real volume. All comparisons of volumes below have finite upper measure. -/
def vol3 (s : Set V3) : ℝ := (volume s).toReal

def erosionRoot (s : Set V3) : ℝ := vol3 s ^ ((2 : ℝ) + 1)⁻¹

lemma erosionRoot_nonneg (s : Set V3) : 0 ≤ erosionRoot s :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

lemma erosionRoot_cube (s : Set V3) : erosionRoot s ^ 3 = vol3 s := by
  unfold erosionRoot
  have hv : 0 ≤ vol3 s := ENNReal.toReal_nonneg
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num]
  exact Real.rpow_inv_natCast_pow hv (by decide)

lemma erosionRoot_smul (s : Set V3) {r : ℝ} (hr : 0 ≤ r) :
    erosionRoot (r • s) = r * erosionRoot s := by
  have hvol : vol3 (r • s) = r ^ 3 * vol3 s := by
    unfold vol3
    rw [Measure.addHaar_smul_of_nonneg volume hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  have hv : 0 ≤ vol3 s := ENNReal.toReal_nonneg
  have hpow : (r ^ 3) ^ ((2 : ℝ) + 1)⁻¹ = r := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num]
    exact Real.pow_rpow_inv_natCast hr (by decide)
  unfold erosionRoot
  rw [hvol, Real.mul_rpow (pow_nonneg hr _) hv, hpow]

lemma erosionRoot_mono {A B : Set V3} (h : A ⊆ B) (hB : IsCompact B) :
    erosionRoot A ≤ erosionRoot B :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hB.measure_ne_top (measure_mono h)) (by positivity)

variable {u : Fin 7 → V3} {b : Fin 7 → ℝ}

/-- For unit normals the shifted inequalities describe exactly the centres
of closed balls of radius `t` contained in the original body. -/
theorem erosion_eq_closedBall_centres (hu : ∀ i, ‖u i‖ = 1) (b : Fin 7 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    body u (fun i => b i - t) = {x | Metric.closedBall x t ⊆ body u b} := by
  ext x
  constructor
  · intro hx y hy i
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h := real_inner_le_norm (u i) (y - x)
    rw [inner_sub_right, hu i, one_mul] at h
    linarith only [h, hy, hx i]
  · intro hx i
    have hm : x + t • u i ∈ Metric.closedBall x t := by
      apply Metric.mem_closedBall.mpr
      apply le_of_eq
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, hu i, mul_one]
    have h := hx hm i
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu i,
      one_pow, mul_one] at h
    exact le_sub_iff_add_le.mpr h

lemma erosion_closed (u : Fin 7 → V3) (b : Fin 7 → ℝ) : IsClosed (body u b) := by
  rw [body, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma erosion_subset (u : Fin 7 → V3) (b : Fin 7 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    body u (fun i => b i - t) ⊆ body u b :=
  fun _ hx i => (hx i).trans (sub_le_self _ ht)

lemma erosion_compact (hP : IsCompact (body u b)) {t : ℝ} (ht : 0 ≤ t) :
    IsCompact (body u (fun i => b i - t)) :=
  hP.of_isClosed_subset (erosion_closed _ _) (erosion_subset _ _ ht)

lemma erosion_nonempty (u : Fin 7 → V3) (hb : ∀ i, 0 ≤ b i) :
    (body u b).Nonempty :=
  ⟨0, fun i => by simpa using hb i⟩

lemma erosion_interval (u : Fin 7 → V3) (hb : ∀ i, 0 < b i) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Ioo 0 e, (body u (fun i => b i - t)).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  refine ⟨b j, hb j, fun t ht => erosion_nonempty u fun i => sub_nonneg.mpr ?_⟩
  exact ht.2.le.trans (hj i (Finset.mem_univ i))

variable (bm : ∀ {A B : Set (EuclideanSpace ℝ (Fin (2 + 1)))},
  A.Nonempty → MeasurableSet A → B.Nonempty → MeasurableSet B → MeasurableSet (A + B) →
    volume A ^ ((2 : ℝ) + 1)⁻¹ + volume B ^ ((2 : ℝ) + 1)⁻¹ ≤
      volume (A + B) ^ ((2 : ℝ) + 1)⁻¹)

include bm in
lemma erosionRoot_add {A B : Set V3} (ha : A.Nonempty) (hA : IsCompact A)
    (hb : B.Nonempty) (hB : IsCompact B) :
    erosionRoot A + erosionRoot B ≤ erosionRoot (A + B) := by
  have hc := hA.add hB
  have h := bm ha hA.measurableSet hb hB.measurableSet hc.measurableSet
  have hp : 0 ≤ ((2 : ℝ) + 1)⁻¹ := by positivity
  have hreal := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg hp hc.measure_ne_top) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp hA.measure_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hp hB.measure_ne_top)] at hreal
  simpa only [erosionRoot, vol3, ENNReal.toReal_rpow] using hreal

include bm in
/-- A weighted Minkowski sum is contained in any body with dominating bounds. -/
lemma erosion_interpolate {c d : Fin 7 → ℝ}
    (ha : (body u b).Nonempty) (hA : IsCompact (body u b))
    (hc : (body u c).Nonempty) (hC : IsCompact (body u c)) (hD : IsCompact (body u d))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : ∀ i, r * b i + s * c i ≤ d i) :
    r * erosionRoot (body u b) + s * erosionRoot (body u c) ≤ erosionRoot (body u d) := by
  rw [← erosionRoot_smul _ hr, ← erosionRoot_smul _ hs]
  refine (erosionRoot_add bm ha.smul_set (hA.smul r) hc.smul_set (hC.smul s)).trans
    (erosionRoot_mono ?_ hD)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
    (mul_le_mul_of_nonneg_left (hy i) hs)).trans (h i)

/-- The cubic comparison is exact up to terms tending to zero with t. -/
lemma erosion_cubic {x y w t : ℝ} (ht : 0 < t) (hy : 0 ≤ y)
    (h : y + t * w ≤ x) :
    3 * x ^ 2 * w - 3 * x * w ^ 2 * t + w ^ 3 * t ^ 2 ≤ (x ^ 3 - y ^ 3) / t := by
  apply (le_div_iff₀ ht).mpr
  calc
    _ = x ^ 3 - (x - t * w) ^ 3 := by ring
    _ ≤ _ := sub_le_sub_left (pow_le_pow_left₀ hy (le_sub_iff_add_le.mpr h) 3) _

include bm in
/-- The inner volume derivative bounds the volume of the tangential body. -/
theorem erosion_inequality (hb : ∀ i, 0 < b i) (hP : IsCompact (body u b))
    (hQ : IsCompact (body u (fun _ => 1))) {F : ℝ}
    (hF : Tendsto (fun t : ℝ => (vol3 (body u b) -
      vol3 (body u (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 F)) :
    27 * vol3 (body u b) ^ 2 * vol3 (body u (fun _ => 1)) ≤ F ^ 3 := by
  let x := erosionRoot (body u b)
  let w := erosionRoot (body u (fun _ => 1))
  let p := fun t : ℝ => 3 * x ^ 2 * w - 3 * x * w ^ 2 * t + w ^ 3 * t ^ 2
  have hp : Tendsto p (𝓝[>] 0) (𝓝 (3 * x ^ 2 * w)) := by
    have h : Continuous p := by unfold p; fun_prop
    simpa [p] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl : 3 * x ^ 2 * w ≤ F := by
    refine le_of_tendsto_of_tendsto hp hF ?_
    obtain ⟨e, he, hne⟩ := erosion_interval u hb
    filter_upwards [Ioo_mem_nhdsGT he] with t ht
    have h := erosion_interpolate bm (hne t ht) (erosion_compact hP ht.1.le)
      (erosion_nonempty (b := fun _ => 1) u (fun _ => zero_le_one)) hQ hP zero_le_one ht.1.le
      (fun i => by simp)
    rw [one_mul] at h
    change p t ≤ (vol3 (body u b) - vol3 (body u (fun i => b i - t))) / t
    rw [← erosionRoot_cube (body u b), ← erosionRoot_cube (body u (fun i => b i - t))]
    exact erosion_cubic ht.1 (erosionRoot_nonneg _) h
  have hw : 0 ≤ w := erosionRoot_nonneg _
  calc
    _ = (3 * x ^ 2 * w) ^ 3 := by
      rw [← erosionRoot_cube (body u b), ← erosionRoot_cube (body u (fun _ => 1))]
      change 27 * (x ^ 3) ^ 2 * w ^ 3 = _
      ring
    _ ≤ F ^ 3 := pow_le_pow_left₀ (by positivity) hl 3

lemma erosion_secants {x y z s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : (1 - s / t) * x + s / t * z ≤ y) :
    (x - y) / s ≤ (x - z) / t := by
  rw [div_le_div_iff₀ hs ht]
  field_simp at h
  linarith only [h]

include bm in
lemma erosionRoot_slope_limit (hb : ∀ i, 0 < b i) (hP : IsCompact (body u b)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => (erosionRoot (body u b) -
      erosionRoot (body u (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 L) := by
  let g := fun t : ℝ => (erosionRoot (body u b) - erosionRoot (body u (fun i => b i - t))) / t
  obtain ⟨e, he, hne⟩ := erosion_interval u hb
  have hm : MonotoneOn g (Ioo 0 e) := by
    intro s hs t ht hst
    have ht0 := ht.1
    have hr := sub_nonneg.mpr ((div_le_one ht0).mpr hst)
    have hv := div_nonneg hs.1.le ht.1.le
    refine erosion_secants hs.1 ht.1 (erosion_interpolate bm
      (erosion_nonempty u (fun i => (hb i).le)) hP (hne t ht) (erosion_compact hP ht.1.le)
      (erosion_compact hP hs.1.le) hr hv ?_)
    intro i
    apply le_of_eq
    field_simp
    ring
  have hlow : BddBelow (g '' Ioo 0 e) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (erosionRoot_mono (erosion_subset u b ht.1.le) hP)) ht.1.le
  exact ⟨_, hm.tendsto_nhdsWithin_Ioo_right (by simpa using he) hlow⟩

/-- Factor the difference of cubes to transfer a right-hand slope limit. -/
lemma erosion_cube_limit (x : ℝ) (v : ℝ → ℝ) {L : ℝ}
    (h : Tendsto (fun t : ℝ => (x - v t) / t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ => (x ^ 3 - v t ^ 3) / t) (𝓝[>] 0) (𝓝 (3 * x ^ 2 * L)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto (fun _ : ℝ => x) (𝓝[>] 0) (𝓝 x) := tendsto_const_nhds
  have hv : Tendsto v (𝓝[>] 0) (𝓝 x) := by
    have hprod := hx.sub (h.mul ht)
    rw [mul_zero, sub_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    rw [div_mul_cancel₀ _ ht'.ne', sub_sub_cancel]
  have hc := (((hx.pow 2).add (hx.mul hv)).add (hv.pow 2)).mul h
  rw [show (x ^ 2 + x * x + x ^ 2) * L = 3 * x ^ 2 * L by ring] at hc
  refine hc.congr' ?_
  filter_upwards with t
  ring

include bm in
/-- The right-hand limit exists whenever the original body is compact and all
seven support bounds are positive. This does not require compactness of Q. -/
theorem erosion_limit_exists (hb : ∀ i, 0 < b i) (hP : IsCompact (body u b)) :
    ∃ F : ℝ, Tendsto (fun t : ℝ => (vol3 (body u b) -
      vol3 (body u (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 F) := by
  obtain ⟨L, hL⟩ := erosionRoot_slope_limit bm hb hP
  have h := erosion_cube_limit (erosionRoot (body u b))
    (fun t => erosionRoot (body u (fun i => b i - t))) hL
  simp only [erosionRoot_cube] at h
  exact ⟨_, h⟩

include bm in
/-- Combined inner Minkowski content reduction. -/
theorem erosion_reduction (hb : ∀ i, 0 < b i) (hP : IsCompact (body u b))
    (hQ : IsCompact (body u (fun _ => 1))) :
    ∃ F : ℝ, Tendsto (fun t : ℝ => (vol3 (body u b) -
      vol3 (body u (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 F) ∧
      27 * vol3 (body u b) ^ 2 * vol3 (body u (fun _ => 1)) ≤ F ^ 3 := by
  obtain ⟨F, hF⟩ := erosion_limit_exists bm hb hP
  exact ⟨F, hF, erosion_inequality bm hb hP hQ hF⟩

end Seven

#print axioms Seven.erosion_eq_closedBall_centres
#print axioms Seven.erosion_inequality
#print axioms Seven.erosion_limit_exists
#print axioms Seven.erosion_reduction
