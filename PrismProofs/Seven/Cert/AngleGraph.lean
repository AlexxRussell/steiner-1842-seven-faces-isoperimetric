module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! An angular graph in the reciprocal coordinate. -/
open Real Set
noncomputable section
namespace Seven.Cert

def curve (s : ℝ) : ℝ := π/4 + arctan (1-2*s)
def denom (s : ℝ) := s^2+(1-s)^2
def slope (s : ℝ) : ℝ := -1 / denom s

theorem angle_eq {x : ℝ} (hx : 0 ≤ x) : arctan x = curve (1/(1+x)) := by
  have he := arctan_add (show x*(-1) < 1 by linarith)
  rw [arctan_neg,arctan_one,show (x + -1)/(1-x*(-1)) = 1-2*(1/(1+x)) by
    rw [mul_neg_one,sub_neg_eq_add]
    field_simp
    ring] at he
  unfold curve
  linarith only [he]

theorem denom_half (s : ℝ) : 1/2 ≤ denom s := by
  unfold denom
  nlinarith only [sq_nonneg (s-1/2)]

theorem denom_pos (s : ℝ) : 0 < denom s := by linarith only [denom_half s]

theorem curve_deriv (s : ℝ) : HasDerivAt curve (slope s) s := by
  have h := ((hasDerivAt_id' s).const_mul (2:ℝ)).const_sub (1:ℝ)
  convert! h.arctan.const_add (π/4) using 1
  unfold slope
  have hd := denom_pos s
  field_simp
  unfold denom
  ring

theorem curve_continuous : Continuous curve :=
  continuous_iff_continuousAt.mpr fun s => (curve_deriv s).continuousAt

theorem slope_diff (s m : ℝ) :
    slope s - slope m = (s-m)*(2*(s+m)-2)/(denom s*denom m) := by
  have hs := denom_pos s
  have hm := denom_pos m
  unfold slope
  field_simp
  unfold denom
  ring

theorem slope_left {s m : ℝ} (hs : s ≤ m) (hm : m ≤ 1/2) : slope m ≤ slope s := by
  rw [← sub_nonneg,slope_diff]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) (by linarith))
    (mul_pos (denom_pos s) (denom_pos m)).le

theorem slope_right {s m : ℝ} (hs : 1/2 ≤ s) (hm : s ≤ m) : slope s ≤ slope m := by
  rw [← sub_nonneg,slope_diff]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by linarith))
    (mul_pos (denom_pos m) (denom_pos s)).le

theorem secant {s m : ℝ} (h : s < m) :
    ∃ x ∈ Ioo s m, slope x * (m-s) = curve m - curve s := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope curve slope h curve_continuous.continuousOn
    (fun x _ => curve_deriv x)
  exact ⟨x,hx,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩

theorem angle_tangent {a b m s : ℝ} (_ha : a ≤ m) (hb : m ≤ b) (hs : s ∈ Icc a b)
    (h : b ≤ 1/2) : curve s ≤ curve m + slope m * (s-m) := by
  rcases lt_trichotomy s m with hh|hh|hh
  · obtain ⟨x,hx,he⟩ := secant hh
    have hp := mul_le_mul_of_nonneg_right (slope_left hx.2.le (hb.trans h)) (sub_pos.mpr hh).le
    linarith only [he,hp]
  · simp [hh]
  · obtain ⟨x,hx,he⟩ := secant hh
    have hp := mul_le_mul_of_nonneg_right (slope_left hx.1.le
      (hx.2.le.trans (hs.2.trans h))) (sub_pos.mpr hh).le
    linarith only [he,hp]

theorem angle_tangent_rev {a b m s : ℝ} (ha : a ≤ m) (_hb : m ≤ b) (hs : s ∈ Icc a b)
    (h : 1/2 ≤ a) : curve m + slope m * (s-m) ≤ curve s := by
  rcases lt_trichotomy s m with hh|hh|hh
  · obtain ⟨x,hx,he⟩ := secant hh
    have hp := mul_le_mul_of_nonneg_right (slope_right
      ((h.trans hs.1).trans hx.1.le) hx.2.le) (sub_pos.mpr hh).le
    linarith only [he,hp]
  · simp [hh]
  · obtain ⟨x,hx,he⟩ := secant hh
    have hp := mul_le_mul_of_nonneg_right (slope_right (h.trans ha) hx.1.le) (sub_pos.mpr hh).le
    linarith only [he,hp]

theorem angle_chord {a b s : ℝ} (hs : s ∈ Icc a b) (h : 1/2 ≤ a) :
    (b-a)*curve s ≤ (b-s)*curve a + (s-a)*curve b := by
  have hl := angle_tangent_rev hs.1 hs.2 (left_mem_Icc.mpr (hs.1.trans hs.2)) h
  have hr := angle_tangent_rev hs.1 hs.2 (right_mem_Icc.mpr (hs.1.trans hs.2)) h
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs.1)]

theorem angle_chord_rev {a b s : ℝ} (hs : s ∈ Icc a b) (h : b ≤ 1/2) :
    (b-s)*curve a + (s-a)*curve b ≤ (b-a)*curve s := by
  have hl := angle_tangent hs.1 hs.2 (left_mem_Icc.mpr (hs.1.trans hs.2)) h
  have hr := angle_tangent hs.1 hs.2 (right_mem_Icc.mpr (hs.1.trans hs.2)) h
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs.1)]

end Seven.Cert
