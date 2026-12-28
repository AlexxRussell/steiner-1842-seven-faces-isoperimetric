module

public import PrismProofs.Seven.Base
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A single choice of angular coordinates at each unit normal. -/

open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section
namespace Seven

namespace Turning

local notation "Vec" => Fin 3 → ℝ

private theorem inner_dot (x y : Space) :
    ⟪x,y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- A nonzero tangent vector, chosen without reference to any corner. -/
private theorem tangent (p : Vec) : ∃ u : Vec, p ⬝ᵥ u = 0 ∧ 0 < u ⬝ᵥ u := by
  by_cases h : p 0 = 0
  · exact ⟨![1, 0, 0], by simp; exact h, by simp⟩
  · refine ⟨![-p 1, p 0, 0], ?_, ?_⟩
    · simp
      change -(p 0 * p 1)+p 1 * p 0 = 0
      ring
    · simp only [Matrix.vec3_dotProduct, Matrix.cons_val, neg_mul_neg, zero_mul, add_zero]
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

/-- Components along the perpendicular, equally long vectors u and p × u. -/
private def coord (p u x : Vec) : ℂ := ⟨u ⬝ᵥ x, x ⬝ᵥ (p ⨯₃ u)⟩

private theorem coord_mul (p u q r : Vec) (hp : p ⬝ᵥ p = 1) (hu : p ⬝ᵥ u = 0) :
    coord p u r * conj (coord p u q) =
      ((u ⬝ᵥ u : ℝ) : ℂ) *
        (⟨q ⬝ᵥ r - (p ⬝ᵥ q) * (p ⬝ᵥ r), p ⬝ᵥ (q ⨯₃ r)⟩ : ℂ) := by
  apply Complex.ext
  · have h := cross_dot_cross p (u ⨯₃ q) p (u ⨯₃ r)
    rw [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul',
      dotProduct_comm u p, hu, zero_smul, zero_smul, sub_zero, sub_zero,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hp, cross_dot_cross,
      dotProduct_comm q u, dotProduct_comm (u ⨯₃ q) p,
      ← triple_product_permutation q p u, ← triple_product_permutation r p u] at h
    simp only [coord, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination h
  · have h := cross_dot_cross q r u (p ⨯₃ u)
    rw [cross_cross_eq_smul_sub_smul', hu, zero_smul, sub_zero,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (q ⨯₃ r) p,
      dotProduct_comm q u, dotProduct_comm r u] at h
    simp only [coord, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination -h

private def slope (a : ℝ) : ℂ := ⟨1, a⟩

private theorem slope_ne (a : ℝ) : slope a ≠ 0 :=
  fun h => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re h)

private theorem slope_arg (a : ℝ) : (slope a).arg = Real.arctan a := by
  rw [Complex.arg_of_re_nonneg (show 0 ≤ (slope a).re from zero_le_one),
    Complex.norm_eq_sqrt_sq_add_sq, Real.arctan_eq_arcsin]
  simp [slope]

/-- The arctangent sum already lies in the interval of principal arguments. -/
private theorem arg_of_identities (z : ℂ) (a b h k : ℝ) (hh : 0 < h) (hk : 0 < k)
    (him : h * z.im = k * (a + b)) (hre : h * z.re = k * (1 - a * b)) :
    z.arg = Real.arctan a + Real.arctan b := by
  have he : (h : ℂ) * z = (k : ℂ) * (slope a * slope b) := by
    apply Complex.ext
    · simpa [slope] using hre
    · simpa [slope, add_comm] using him
  have hrange : (slope a).arg + (slope b).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [slope_arg, slope_arg]
    constructor
    · linarith only [Real.neg_pi_div_two_lt_arctan a, Real.neg_pi_div_two_lt_arctan b]
    · linarith only [Real.arctan_lt_pi_div_two a, Real.arctan_lt_pi_div_two b]
  rw [← Complex.arg_ofReal_mul hh z, he, Complex.arg_ofReal_mul hk _,
    Complex.arg_mul (slope_ne a) (slope_ne b) hrange, slope_arg, slope_arg]

/-- The positive argument takes a principal starting angle past the cut at most once. -/
private theorem compare (x y z : ℂ) (d : ℝ) (hd : 0 < d) (hz : 0 < z.im)
    (h : y * conj x = (d : ℂ) * z) :
    0 < z.arg ∧ (z.arg = y.arg - x.arg ∨ z.arg = y.arg - x.arg + 2 * Real.pi) := by
  have hpos : 0 < z.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
      (fun e => hz.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  refine ⟨hpos, ?_⟩
  have hne : z ≠ 0 := fun e => hz.ne' (congrArg Complex.im e)
  have hprod : y * conj x ≠ 0 := h.symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hne
  obtain ⟨hy, hx⟩ := mul_ne_zero_iff.mp hprod
  have hang := Complex.arg_mul_coe_angle hy hx
  rw [h, Complex.arg_ofReal_mul hd _, Complex.arg_conj_coe_angle, ← sub_eq_add_neg] at hang
  have hyarg := sub_eq_iff_eq_add.mp hang.symm
  rw [← Real.Angle.coe_add, Complex.arg_coe_angle_eq_iff_eq_toReal] at hyarg
  rcases le_or_gt (z.arg + x.arg) Real.pi with hle | hgt
  · have hlo : -Real.pi < z.arg + x.arg := by
      linarith only [Complex.neg_pi_lt_arg x, hpos]
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hlo, hle⟩] at hyarg
    left
    linarith only [hyarg]
  · have hhi : z.arg + x.arg ≤ 3 * Real.pi := by
      linarith only [Complex.arg_le_pi z, Complex.arg_le_pi x, Real.pi_pos]
    rw [Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hgt, hhi⟩] at hyarg
    right
    linarith only [hyarg]

end Turning

open Turning in
/-- At a unit normal, one phase function works for all positively oriented corners. -/
theorem exists_phase (p : Space) (hp : ⟪p,p⟫_ℝ = 1) :
    ∃ f : Space → ℝ, ∀ (q r v : Space), Corner p q r v →
      hs v * det p q r = (1 - ⟪p,q⟫_ℝ) * (1 - ⟪p,r⟫_ℝ) * (ratio p q v + ratio r p v) →
      hs v * (⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ * ⟪p,r⟫_ℝ) =
        (1 - ⟪p,q⟫_ℝ) * (1 - ⟪p,r⟫_ℝ) * (1 - ratio p q v * ratio r p v) →
      0 < hs v →
      0 < turn p q r v ∧
        (turn p q r v = f r - f q ∨ turn p q r v = f r - f q + 2 * Real.pi) := by
  obtain ⟨u, hpu, hu⟩ := tangent p.ofLp
  refine ⟨fun x => (coord p.ofLp u x.ofLp).arg, ?_⟩
  intro q r v hc him hre hh
  let z : ℂ := ⟨⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ * ⟪p,r⟫_ℝ, det p q r⟩
  have hpr : ⟪p,r⟫_ℝ < 1 := by rw [real_inner_comm]; exact hc.rp
  have hk := mul_pos (sub_pos.mpr hc.pq) (sub_pos.mpr hpr)
  have ht : z.arg = turn p q r v :=
    arg_of_identities z (ratio p q v) (ratio r p v) _ _ hh hk him hre
  have hm : coord p.ofLp u r.ofLp * conj (coord p.ofLp u q.ofLp) =
      ((u ⬝ᵥ u : ℝ) : ℂ) * z := by
    rw [inner_dot] at hp
    unfold z det
    rw [inner_dot, inner_dot, inner_dot, ← triple_product_eq_det]
    exact coord_mul _ _ _ _ hp hpu
  rw [← ht]
  exact Turning.compare _ _ z _ hu hc.orient hm

end Seven
