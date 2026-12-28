module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PrismProofs.Seven.Cert.AngleGraph

@[expose] public section

/-! A uniform two-sided quadratic error bound, including intervals
crossing the inflection point. -/
open Real Set
noncomputable section
namespace Seven.Cert

private theorem factor_bound (s m : ℝ) :
    |(2*(s+m)-2)/(denom s*denom m)| ≤ 4 := by
  rw [abs_div,abs_of_pos (mul_pos (denom_pos s) (denom_pos m)),
    div_le_iff₀ (mul_pos (denom_pos s) (denom_pos m)),abs_le]
  have h : 4 * (denom s*denom m) =
      1+(2*s-1)^2+(2*m-1)^2+((2*s-1)*(2*m-1))^2 := by unfold denom;ring
  rw [h]
  constructor
  · linarith only [sq_nonneg (2*s-1+1/2),sq_nonneg (2*m-1+1/2),
      sq_nonneg ((2*s-1)*(2*m-1))]
  · linarith only [sq_nonneg (2*s-1-1/2),sq_nonneg (2*m-1-1/2),
      sq_nonneg ((2*s-1)*(2*m-1))]

private def errorAt (k m s : ℝ) :=
  2*(s-m)^2 + k*(curve s - (curve m + slope m*(s-m)))

private def factor (k m s : ℝ) :=
  4+k*((2*(s+m)-2)/(denom s*denom m))

private theorem error_deriv (k m s : ℝ) :
    HasDerivAt (errorAt k m) ((s-m)*factor k m s) s := by
  have h := (hasDerivAt_id' s).sub_const m
  have he := ((h.pow 2).const_mul (2:ℝ)).add
    (((curve_deriv s).sub ((h.const_mul (slope m)).const_add (curve m))).const_mul k)
  convert! he using 1
  norm_num
  unfold factor
  linear_combination -k * slope_diff s m

private theorem error_pos (k : ℝ) (hk : |k| = 1) (s m : ℝ) :
    0 ≤ errorAt k m s := by
  have hp (x : ℝ) : 0 ≤ factor k m x := by
    have ha := (abs_le.mp (show |k*((2*(x+m)-2)/(denom x*denom m))| ≤ 4 by
      rw [abs_mul,hk,one_mul];exact factor_bound x m)).1
    unfold factor
    linarith only [ha]
  have hc : Continuous (errorAt k m) :=
    continuous_iff_continuousAt.mpr fun x => (error_deriv k m x).continuousAt
  have hm : errorAt k m m = 0 := by simp [errorAt]
  rcases lt_trichotomy s m with hs|hs|hs
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (errorAt k m) (fun t => (t-m)*factor k m t)
      hs hc.continuousOn (fun t _ => error_deriv k m t)
    rw [eq_div_iff (sub_pos.mpr hs).ne',hm] at he
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) (hp x)) (sub_nonneg.mpr hs.le)
    linarith only [he,hh]
  · rw [hs, hm]
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (errorAt k m) (fun t => (t-m)*factor k m t)
      hs hc.continuousOn (fun t _ => error_deriv k m t)
    rw [eq_div_iff (sub_pos.mpr hs).ne',hm] at he
    have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (hp x)) (sub_nonneg.mpr hs.le)
    linarith only [he,hh]

theorem angle_error (s m : ℝ) :
    |curve s - (curve m + slope m * (s-m))| ≤ 2 * (s-m)^2 := by
  have h1 := error_pos 1 (by norm_num) s m
  have h2 := error_pos (-1) (by norm_num) s m
  unfold errorAt at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

end Seven.Cert
