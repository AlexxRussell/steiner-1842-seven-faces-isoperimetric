module

public import PrismProofs.Seven.DartFacts
public import PrismProofs.Seven.Transfer
public import PrismProofs.Seven.Endpoints
public import PrismProofs.Seven.CornerAlgebra
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Pairing costs and tetrahedral determinants at a polar edge. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Seven

def discount (D x : ℝ) := D - 90*D / max 90 (50+(10*|x|+21)*D)

theorem fee_discount (D x : ℝ) : fee D x = D*x-discount D x*x := by
  unfold fee discount
  ring

theorem discount_nn {D : ℝ} (hd : 0 ≤ D) (x : ℝ) : 0 ≤ discount D x := by
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (lt_max_of_lt_left (by norm_num : (0:ℝ) < 90))).mpr
  rw [mul_comm 90 D]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hd

theorem discount_le {D x y : ℝ} (hd : 0 ≤ D) (hs : 0 ≤ x+y) (hn : x < 0) :
    discount D x ≤ discount D y := by
  have hy : 0 < y := by linarith
  have hab : |x| ≤ |y| := by rw [abs_of_neg hn,abs_of_pos hy]; linarith
  unfold discount
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
    (lt_max_of_lt_left (by norm_num : (0:ℝ) < 90))
    (max_le_max le_rfl (add_le_add_right
      (mul_le_mul_of_nonneg_right (by linarith) hd) _))) _

theorem fee_pair {D x y : ℝ} (hd : 0 ≤ D) (hs : 0 ≤ x+y) :
    fee D x + fee D y ≤ D*x+D*y := by
  have h := pay_pair hs (discount_nn hd x) (discount_nn hd y) (discount_le hd hs)
    (discount_le hd (by linarith))
  rw [fee_discount,fee_discount]
  linarith

section
variable {p q r v w : Space}

/-- The signed sum is the area determinant, including a flat diagonal. -/
theorem signed_edge (h : Corner p q r v) (hp : ⟪p,w⟫_ℝ = 1)
    (hq : ⟪q,w⟫_ℝ = 1) (hr : ⟪r,w⟫_ℝ ≤ 1) :
    dsq p q * ratio p q v + dsq q p * ratio q p w = |det p v w| := by
  have h1 := CornerAlgebra.det_pair p q v p q r
  have h2 := CornerAlgebra.det_pair p q w p q r
  have h3 := CornerAlgebra.det_pair p v w p q r
  rw [h.pp,h.qq,real_inner_comm p q,real_inner_comm p v,real_inner_comm q v,
    real_inner_comm r v,h.pv,h.qv,h.rv] at h1
  rw [h.pp,h.qq,real_inner_comm p q,real_inner_comm p w,real_inner_comm q w,
    real_inner_comm r w,hp,hq] at h2
  rw [h.pp,real_inner_comm p v,real_inner_comm q v,real_inner_comm r v,h.pv,h.qv,h.rv,
    real_inner_comm p w,real_inner_comm q w,real_inner_comm r w,hp,hq] at h3
  have hd : det p v w ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ h.orient
    linarith only [h3,mul_nonneg (sub_nonneg.mpr h.pq.le) (sub_nonneg.mpr hr)]
  have he : det p q v-det p q w = -(1+⟪p,q⟫_ℝ)*det p v w := by
    apply mul_right_cancel₀ h.orient.ne'
    linear_combination h1 - h2 + (1+⟪p,q⟫_ℝ)*h3
  rw [abs_of_nonpos hd]
  unfold dsq ratio
  rw [real_inner_comm p q,det_flip p q w]
  have hpq := sub_pos.mpr h.pq
  have hpq' := corner_base h
  field_simp
  linarith only [he]

theorem pair_paid_le (h : Corner p q r v) (hp : ⟪p,w⟫_ℝ = 1)
    (hq : ⟪q,w⟫_ℝ = 1) (hr : ⟪r,w⟫_ℝ ≤ 1) :
    fee (dsq p q) (ratio p q v) + fee (dsq q p) (ratio q p w) ≤ |det p v w| := by
  have hs : dsq q p = dsq p q := by unfold dsq; rw [real_inner_comm p q]
  have hd : 0 < dsq p q := div_pos (sub_pos.mpr h.pq) (corner_base h)
  have he := signed_edge h hp hq hr
  rw [hs,← mul_add] at he
  have hn := nonneg_of_mul_nonneg_right (he.symm ▸ abs_nonneg (det p v w) :
    0 ≤ dsq p q * (ratio p q v + ratio q p w)) hd
  rw [hs,← he,mul_add]
  exact fee_pair hd.le hn

/-- If a second unit normal touches both endpoints of a nondegenerate
tetrahedron, its determinant with that edge is forced. -/
private theorem opposite_det (hp : ⟪p,v⟫_ℝ = 1) (hp' : ⟪p,w⟫_ℝ = 1)
    (hq : ⟪q,v⟫_ℝ = 1) (hq' : ⟪q,w⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ < 1)
    (hpp : ⟪p,p⟫_ℝ = 1) (hqq : ⟪q,q⟫_ℝ = 1) : det v w q = -det v w p := by
  have h1 : ⟪v,q-p⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_comm q v,real_inner_comm p v,hp,hq,sub_self]
  have h2 : ⟪w,q-p⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_comm q w,real_inner_comm p w,hp',hq',sub_self]
  have he := endpoint_slopes p q h1 h2
  rw [inner_sub_right,inner_sub_right,hqq,real_inner_comm p q] at he
  rw [hpp] at he
  apply mul_right_cancel₀ (sub_pos.mpr hpq).ne'
  linear_combination he

theorem only_two_normals (hpp : ⟪p,p⟫_ℝ = 1) (hqq : ⟪q,q⟫_ℝ = 1) (hrr : ⟪r,r⟫_ℝ = 1)
    (hpq : ⟪p,q⟫_ℝ < 1) (hpr : ⟪p,r⟫_ℝ < 1) (hqr : ⟪q,r⟫_ℝ < 1)
    (hp : ⟪p,v⟫_ℝ = 1) (hp' : ⟪p,w⟫_ℝ = 1) (hq : ⟪q,v⟫_ℝ = 1)
    (hq' : ⟪q,w⟫_ℝ = 1) (hr : ⟪r,v⟫_ℝ = 1) (hr' : ⟪r,w⟫_ℝ = 1) : det p v w = 0 := by
  rw [← det_cyc p v w]
  linarith only [opposite_det hp hp' hq hq' hpq hpp hqq,
    opposite_det hp hp' hr hr' hpr hpp hrr,opposite_det hq hq' hr hr' hqr hqq hrr]

end

end Seven
