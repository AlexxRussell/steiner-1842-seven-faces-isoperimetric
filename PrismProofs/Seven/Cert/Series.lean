module

public import PrismProofs.Seven.Cert.AngleCode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The finite arctangent sums have one-sided error of known sign
on the entire positive half-line. No infinite series is required. -/
open Real Set
noncomputable section
namespace Seven.Cert

private def partialAt : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => partialAt n x + (-1:ℝ)^n*x^(2*n+1)/(2*n+1:ℝ)

private theorem at_zero (n : ℕ) : partialAt n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [partialAt,ih]

private theorem residual (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => arctan y - partialAt n y)
      ((-1:ℝ)^n*x^(2*n)/(1+x^2)) x := by
  induction n with
  | zero => simpa [partialAt] using hasDerivAt_arctan x
  | succ n ih =>
    have ht : HasDerivAt (fun y : ℝ => (-1:ℝ)^n*y^(2*n+1)/(2*n+1:ℝ))
        ((-1:ℝ)^n * x^(2*n)) x := by
      convert! (((hasDerivAt_id' x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const
        (2*n+1:ℝ) using 1
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one]
      field_simp
    simp only [partialAt,← sub_sub]
    convert! ih.sub ht using 1
    rw [show 2*(n+1) = 2*n+2 by omega,pow_add,pow_succ (-1:ℝ)]
    field_simp
    ring

private theorem alternating (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * (arctan x - partialAt n x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [at_zero]
  let f := fun x => arctan x - partialAt n x
  let g := fun x : ℝ => (-1:ℝ)^n * x^(2*n)/(1+x^2)
  have hd : ∀ y, HasDerivAt f (g y) y := residual n
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g h
    (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    (fun y _ => hd y)
  have h0 : f 0 = 0 := by simp [f,at_zero]
  rw [h0,sub_zero,sub_zero,eq_div_iff h.ne'] at he
  change 0 ≤ (-1:ℝ)^n*f x
  rw [← he]
  have hp := hc.1
  unfold g
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_self_nonneg _) (by positivity))
    (by positivity)) h.le

private theorem odds_pos (n : ℕ) : 0 < odds n := by
  induction n with
  | zero => norm_num [odds]
  | succ n ih =>
    rw [odds]
    positivity

private theorem series_eq (a b : ℤ) (hb : 0 < b) (n : ℕ) :
    (series a b n : ℝ) = partialAt n (a/b) * ((odds n:ℝ) * (b:ℝ)^(2*n)) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  induction n with
  | zero => simp [series,partialAt]
  | succ n ih =>
    rw [series,partialAt,odds]
    push_cast
    rw [ih, show 2*(n+1) = 2*n+1+1 by omega,pow_succ (b:ℝ) (2*n+1),
      add_mul (partialAt n _) _ _]
    have h : ((a:ℝ)/b)^(2*n+1)*(b:ℝ)^(2*n+1) = (a:ℝ)^(2*n+1) := by
      rw [← mul_pow,div_mul_cancel₀ _ hp.ne']
    have ht : ((-1:ℝ)^n*((a:ℝ)/b)^(2*n+1)/(2*n+1:ℝ)) *
        ((odds n:ℝ)*(2*n+1:ℝ)*((b:ℝ)^(2*n+1)*b)) =
        (-1:ℝ)^n*(a:ℝ)^(2*n+1)*odds n*b := by
      rw [← h]
      have hn : (2*n+1:ℝ) ≠ 0 := by positivity
      field_simp
    rw [ht,pow_succ (b:ℝ) (2*n)]
    ring

private theorem round_up (a b : ℤ) (hb : 0 < b) :
    (a:ℝ) / (b:ℝ) ≤ ((a/b+1:ℤ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr
  have h : a ≤ (a/b+1)*b := by
    have hm := Int.emod_lt_of_pos a hb
    have he := Int.emod_add_mul_ediv a b
    linarith only [hm,he]
  exact_mod_cast h

theorem atUpper_sound (a b : ℤ) (neg : Bool) (ha : 0 ≤ a) (hb : 0 < b) :
    (signed neg:ℝ)*arctan ((a:ℝ)/b)*(scale:ℝ) ≤ (atUpper a b neg:ℝ) := by
  let n : ℕ := if neg then 24 else 25
  have hsign : (signed neg:ℝ) = -(-1:ℝ)^n := by cases neg <;> norm_num [n,signed]
  have hsc : (0:ℝ) ≤ scale := by norm_num [scale]
  have hx : (0:ℝ) ≤ a/b := div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)
  have hl : (signed neg:ℝ)*arctan (a/b) ≤ (signed neg:ℝ)*partialAt n (a/b) := by
    rw [hsign]
    linarith only [alternating n _ hx]
  have hd : (0:ℤ) < odds n*b^(2*n) := mul_pos (odds_pos n) (pow_pos hb _)
  apply le_trans _ (round_up (signed neg * scale * series a b n) _ hd)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_pow,series_eq a b hb n,
    ← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne' : (odds n:ℝ)*(b:ℝ)^(2*n) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_right hl hsc]

end Seven.Cert
