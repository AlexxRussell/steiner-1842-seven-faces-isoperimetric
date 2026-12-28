module

public import PrismProofs.Seven.Base
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed edge ratios at a common tangent vertex. -/

open scoped InnerProductSpace
noncomputable section
namespace Seven

namespace CornerAlgebra

private theorem dot_inner (a b : Space) : a.ofLp ⬝ᵥ b.ofLp = ⟪a,b⟫_ℝ := by
  rw [real_inner_comm b a, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Expand the determinant of the matrix of pairings of the two triples. -/
theorem det_pair (a b c d e f : Space) :
    det a b c * det d e f =
      ⟪a,d⟫_ℝ * ⟪b,e⟫_ℝ * ⟪c,f⟫_ℝ - ⟪a,d⟫_ℝ * ⟪b,f⟫_ℝ * ⟪c,e⟫_ℝ
      - ⟪a,e⟫_ℝ * ⟪b,d⟫_ℝ * ⟪c,f⟫_ℝ + ⟪a,e⟫_ℝ * ⟪b,f⟫_ℝ * ⟪c,d⟫_ℝ
      + ⟪a,f⟫_ℝ * ⟪b,d⟫_ℝ * ⟪c,e⟫_ℝ - ⟪a,f⟫_ℝ * ⟪b,e⟫_ℝ * ⟪c,d⟫_ℝ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![a.ofLp, b.ofLp, c.ofLp]
  let B : Matrix (Fin 3) (Fin 3) ℝ := ![d.ofLp, e.ofLp, f.ofLp]
  change A.det * B.det = _
  rw [← Matrix.det_transpose B, ← Matrix.det_mul, Matrix.det_fin_three]
  simp only [← dot_inner]
  rfl

private theorem det_coords (p q r : Space) :
    det p q r = p 0*q 1*r 2-p 0*q 2*r 1-p 1*q 0*r 2+p 1*q 2*r 0
      + p 2*q 0*r 1-p 2*q 1*r 0 :=
  Matrix.det_fin_three ![p.ofLp, q.ofLp, r.ofLp]

private theorem cyclic (p q r : Space) : det q r p = det p q r := by
  rw [det_coords,det_coords]
  ring

variable {p q r v : Space}

private theorem rotate (h : Corner p q r v) : Corner q r p v :=
  ⟨h.qq, h.rr, h.pp, h.qr, h.rp, h.pq, h.qv, h.rv, h.pv, by
    rw [cyclic p q r]
    exact h.orient⟩

private theorem edge_det (h : Corner p q r v) :
    det p q v = (1 - ⟪p,q⟫_ℝ) * ratio p q v :=
  (mul_div_cancel₀ _ (sub_pos.mpr h.pq).ne').symm

/-- The Gram determinant of the two normals and their common tangent vertex. -/
private theorem edge (h : Corner p q r v) :
    hs v * (1 + ⟪p,q⟫_ℝ) = (1 - ⟪p,q⟫_ℝ) * (1 + ratio p q v ^ 2) := by
  have ht := det_pair p q v p q v
  rw [edge_det h, h.pp, h.qq, real_inner_comm p q, real_inner_comm p v,
    real_inner_comm q v, h.pv, h.qv] at ht
  apply mul_left_cancel₀ (sub_pos.mpr h.pq).ne'
  unfold hs
  linear_combination -ht

/-- Multiplication by the oriented volume removes the signed ratio's denominator. -/
private theorem scaled (h : Corner p q r v) :
    det p q r * ratio p q v =
      (1 - ⟪q,r⟫_ℝ) + (1 - ⟪r,p⟫_ℝ) - (1 - ⟪p,q⟫_ℝ) := by
  have ht := det_pair p q r p q v
  rw [edge_det h, h.pp, h.qq, real_inner_comm p q, real_inner_comm q r,
    h.pv, h.qv, h.rv] at ht
  apply mul_left_cancel₀ (sub_pos.mpr h.pq).ne'
  linear_combination ht

private theorem gram (h : Corner p q r v) :
    det p q r ^ 2 =
      2 * (1 + ⟪p,q⟫_ℝ) * (1 - ⟪q,r⟫_ℝ) * (1 - ⟪r,p⟫_ℝ) -
      ((1 - ⟪q,r⟫_ℝ) + (1 - ⟪r,p⟫_ℝ) - (1 - ⟪p,q⟫_ℝ)) ^ 2 := by
  rw [sq (det p q r), det_pair, h.pp, h.qq, h.rr,
    real_inner_comm p q, real_inner_comm q r, real_inner_comm r p]
  ring

end CornerAlgebra

open CornerAlgebra

variable {p q r v : Space}

theorem corner_hp (h : Corner p q r v) : 0 < hs v := by
  have hvp : v ≠ p := by
    intro he
    have hq := h.qv
    rw [he, real_inner_comm p q] at hq
    exact h.pq.ne hq
  have ha := real_inner_self_pos.mpr (sub_ne_zero.mpr hvp)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm p v,
    h.pv, h.pp, sub_self, sub_zero] at ha
  exact ha

theorem corner_base (h : Corner p q r v) : 0 < 1 + ⟪p,q⟫_ℝ := by
  apply pos_of_mul_pos_right _ (corner_hp h).le
  rw [edge h]
  exact mul_pos (sub_pos.mpr h.pq) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))

theorem corner_dsq (h : Corner p q r v) :
    hs v = dsq p q * (1 + ratio p q v ^ 2) := by
  unfold dsq
  rw [div_mul_eq_mul_div, eq_div_iff (corner_base h).ne']
  exact edge h

namespace CornerAlgebra

/-- The volume squared times the height excess is twice the product of the three gaps. -/
private theorem height (h : Corner p q r v) :
    hs v * det p q r ^ 2 =
      2 * (1 - ⟪p,q⟫_ℝ) * (1 - ⟪q,r⟫_ℝ) * (1 - ⟪r,p⟫_ℝ) := by
  apply mul_left_cancel₀ (corner_base h).ne'
  calc
    _ = (hs v * (1 + ⟪p,q⟫_ℝ)) * det p q r ^ 2 := by ring
    _ = (1 - ⟪p,q⟫_ℝ) * (det p q r ^ 2 + (det p q r * ratio p q v) ^ 2) := by
      rw [edge h]
      ring
    _ = _ := by rw [scaled h, gram h]; ring

end CornerAlgebra

theorem corner_sum (h : Corner p q r v) :
    hs v + 1 =
      ratio p q v * ratio q r v + ratio q r v * ratio r p v + ratio r p v * ratio p q v := by
  have hy := scaled (rotate h)
  have hz := scaled (rotate (rotate h))
  rw [cyclic p q r] at hy
  rw [cyclic q r p, cyclic p q r] at hz
  apply mul_left_cancel₀ (pow_ne_zero 2 h.orient.ne')
  calc
    _ = hs v * det p q r ^ 2 + det p q r ^ 2 := by ring
    _ = (det p q r * ratio p q v) * (det p q r * ratio q r v) +
        (det p q r * ratio q r v) * (det p q r * ratio r p v) +
        (det p q r * ratio r p v) * (det p q r * ratio p q v) := by
      rw [height h, gram h, scaled h, hy, hz]
      ring
    _ = _ := by ring

theorem corner_sin (h : Corner p q r v) :
    hs v * det p q r =
      (1 - ⟪p,q⟫_ℝ) * (1 - ⟪p,r⟫_ℝ) * (ratio p q v + ratio r p v) := by
  have hz := scaled (rotate (rotate h))
  rw [cyclic q r p, cyclic p q r] at hz
  rw [real_inner_comm r p]
  apply mul_right_cancel₀ h.orient.ne'
  calc
    _ = hs v * det p q r ^ 2 := by ring
    _ = (1 - ⟪p,q⟫_ℝ) * (1 - ⟪r,p⟫_ℝ) *
        (det p q r * ratio p q v + det p q r * ratio r p v) := by
      rw [height h, scaled h, hz]
      ring
    _ = _ := by ring

theorem corner_cos (h : Corner p q r v) :
    hs v * (⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ * ⟪p,r⟫_ℝ) =
      (1 - ⟪p,q⟫_ℝ) * (1 - ⟪p,r⟫_ℝ) * (1 - ratio p q v * ratio r p v) := by
  have ht := det_pair p q v r p v
  rw [edge_det h, edge_det (rotate (rotate h)), h.pp, real_inner_comm p q,
    real_inner_comm p v, real_inner_comm r v, real_inner_comm p r, h.pv, h.qv, h.rv] at ht
  unfold hs
  linear_combination ht

end Seven
