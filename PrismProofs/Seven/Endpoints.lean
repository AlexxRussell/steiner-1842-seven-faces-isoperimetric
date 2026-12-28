module

public import PrismProofs.Seven.Base
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-! The two endpoints supported by a fixed pair of planes in a simple cut. -/

open scoped InnerProductSpace Matrix
open Finset
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ}

private theorem endpoint_inner (a x : Space) :
    ⟪a,x⟫_ℝ = x.ofLp ⬝ᵥ a.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem endpoint_det (a b c : Space) :
    (a.ofLp ⨯₃ b.ofLp) ⬝ᵥ c.ofLp = det a b c := by
  unfold det
  rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]

/-- A displacement along both planes is parallel to the cross product.
Taking the dot product with a second cross product compares any two slopes. -/
theorem endpoint_slopes {a b x : Space} (c d : Space)
    (ha : ⟪a,x⟫_ℝ = 0) (hb : ⟪b,x⟫_ℝ = 0) :
    det a b c * ⟪d,x⟫_ℝ = det a b d * ⟪c,x⟫_ℝ := by
  have hz : (a.ofLp ⨯₃ b.ofLp) ⨯₃ x.ofLp = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm a.ofLp, dotProduct_comm b.ofLp,
      ← endpoint_inner a x, ← endpoint_inner b x, ha, hb, zero_smul, zero_smul, sub_zero]
  have h := cross_dot_cross (a.ofLp ⨯₃ b.ofLp) x.ofLp c.ofLp d.ofLp
  rw [hz, zero_dotProduct, endpoint_det, endpoint_det, ← endpoint_inner d x,
    ← endpoint_inner c x] at h
  exact sub_eq_zero.mp h.symm

private theorem endpoint_diff {s t : Triple} {v w : Space}
    (hv : hit p b s v) (hw : hit p b t w) (i : Label) (hs : i ∈ s) (ht : i ∈ t) :
    ⟪p i,v - w⟫_ℝ = 0 := by
  rw [inner_sub_right, hv.2 i hs, hw.2 i ht, sub_self]

/-- Three regular planes determine their common hit. -/
theorem hit_unique (P : SimpleCut p b) {i j k : Label}
    (h : ({i,j,k} : Triple) ∈ cells p b) {v w : Space}
    (hv : hit p b {i,j,k} v) (hw : hit p b {i,j,k} w) : v = w := by
  have hd := endpoint_slopes (p k) (v - w)
    (endpoint_diff hv hw i (by simp) (by simp))
    (endpoint_diff hv hw j (by simp) (by simp))
  rw [endpoint_diff hv hw k (by simp) (by simp), mul_zero] at hd
  have hz := (mul_eq_zero.mp hd).resolve_left (P.regular i j k h)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- Two third planes on the same side of the ordered pair give the same cell. -/
theorem same_cell_side (P : SimpleCut p b) {i j k l : Label}
    (hk : ({i,j,k} : Triple) ∈ cells p b) (hl : ({i,j,l} : Triple) ∈ cells p b)
    (sgn : 0 < det (p i) (p j) (p k) * det (p i) (p j) (p l)) : k = l := by
  obtain ⟨hcard, v, hv⟩ := mem_cells.mp hk
  obtain ⟨hcard', w, hw⟩ := mem_cells.mp hl
  have hd := endpoint_slopes (p k) (p l)
    (endpoint_diff hw hv i (by simp) (by simp))
    (endpoint_diff hw hv j (by simp) (by simp))
  have hpos : 0 ≤ ⟪p l,w - v⟫_ℝ := by
    rw [inner_sub_right, hw.2 l (by simp)]
    exact sub_nonneg.mpr (hv.1 l)
  -- Multiplying by the first determinant again gives a square on the left.
  have hmul := mul_nonneg (mul_self_nonneg (det (p i) (p j) (p k))) hpos
  rw [mul_assoc, hd, ← mul_assoc] at hmul
  have hge := nonneg_of_mul_nonneg_right hmul sgn
  rw [inner_sub_right, hv.2 k (by simp), sub_nonneg] at hge
  have hmem := P.exactThree _ w hcard' hw k (le_antisymm (hw.1 k) hge)
  obtain ⟨_, hik, hjk⟩ := card_triple_eq_three_iff.mp hcard
  simpa [hik.symm, hjk.symm] using hmem

/-- Translating a minimizer of a decreasing functional must violate some
constraint. This supplies a positive slope without constructing an entire ray. -/
private theorem endpoint_increasing (P : SimpleCut p b) {v d : Space} {k : Label}
    (hv : v ∈ cut p b) (hk : ⟪p k,d⟫_ℝ < 0) :
    ∃ l, 0 < ⟪p l,d⟫_ℝ := by
  have hc : Continuous (fun x : Space => ⟪p k,x⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨x, hx, hmin⟩ := P.bounded.exists_isMinOn ⟨v, hv⟩ hc.continuousOn
  by_contra h
  have hxd : x + d ∈ cut p b := by
    intro l
    rw [inner_add_right]
    have hle : ⟪p l,d⟫_ℝ ≤ 0 := le_of_not_gt (fun hl => h ⟨l, hl⟩)
    exact (add_le_of_nonpos_right hle).trans (hx l)
  have hle : ⟪p k,x⟫_ℝ ≤ ⟪p k,x + d⟫_ℝ := isMinOn_iff.mp hmin _ hxd
  rw [inner_add_right] at hle
  exact (add_lt_of_neg_right _ hk).not_ge hle

/-- The least threshold of the increasing constraints gives a feasible hit.
Non-increasing constraints remain satisfied at every nonnegative time. -/
private theorem endpoint_first_hit {v d : Space}
    (hv : v ∈ cut p b) (h : ∃ l, 0 < ⟪p l,d⟫_ℝ) :
    ∃ (l : Label) (t : ℝ), 0 < ⟪p l,d⟫_ℝ ∧ v + t • d ∈ cut p b ∧
      ⟪p l,v + t • d⟫_ℝ = b l := by
  let S := univ.filter (fun l => 0 < ⟪p l,d⟫_ℝ)
  let time (l : Label) := (b l - ⟪p l,v⟫_ℝ) / ⟪p l,d⟫_ℝ
  obtain ⟨m, hm⟩ := h
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨mem_univ m, hm⟩⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image time hS
  have hpos : 0 < ⟪p l,d⟫_ℝ := (mem_filter.mp hl).2
  have ht : 0 ≤ time l := div_nonneg (sub_nonneg.mpr (hv l)) hpos.le
  refine ⟨l, time l, hpos, ?_, ?_⟩
  · intro r
    rw [inner_add_right, real_inner_smul_right]
    by_cases hr : 0 < ⟪p r,d⟫_ℝ
    · have hle := hmin r (mem_filter.mpr ⟨mem_univ r, hr⟩)
      exact le_sub_iff_add_le'.mp ((le_div_iff₀ hr).mp hle)
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
        (le_of_not_gt hr))).trans (hv r)
  · unfold time
    rw [inner_add_right, real_inner_smul_right,
      div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

/-- Starting at the given hit, move along the two common planes in the
direction that decreases the third constraint. -/
private theorem endpoint_opposite_exists (P : SimpleCut p b) {i j k : Label}
    (h : ({i,j,k} : Triple) ∈ cells p b) :
    ∃ l : Label, ({i,j,l} : Triple) ∈ cells p b ∧
      det (p i) (p j) (p k) * det (p i) (p j) (p l) < 0 := by
  obtain ⟨hcard, v, hv⟩ := mem_cells.mp h
  let d : Space := -det (p i) (p j) (p k) • WithLp.toLp 2 ((p i).ofLp ⨯₃ (p j).ofLp)
  have hd (r : Label) :
      ⟪p r,d⟫_ℝ = -(det (p i) (p j) (p k) * det (p i) (p j) (p r)) := by
    dsimp only [d]
    rw [real_inner_smul_right, endpoint_inner, WithLp.ofLp_toLp, endpoint_det, neg_mul]
  have hi : ⟪p i,d⟫_ℝ = 0 := by
    dsimp only [d]
    rw [real_inner_smul_right, endpoint_inner, WithLp.ofLp_toLp, dotProduct_comm,
      dot_self_cross, mul_zero]
  have hj : ⟪p j,d⟫_ℝ = 0 := by
    dsimp only [d]
    rw [real_inner_smul_right, endpoint_inner, WithLp.ofLp_toLp, dotProduct_comm,
      dot_cross_self, mul_zero]
  have hk : ⟪p k,d⟫_ℝ < 0 := by
    rw [hd, neg_neg_iff_pos]
    exact mul_self_pos.mpr (P.regular i j k h)
  obtain ⟨l, t, hl, hcut, heq⟩ :=
    endpoint_first_hit hv.1 (endpoint_increasing P hv.1 hk)
  have hil : i ≠ l := fun e => hl.ne' (e ▸ hi)
  have hjl : j ≠ l := fun e => hl.ne' (e ▸ hj)
  refine ⟨l, mem_cells.mpr ⟨card_triple_eq_three_iff.mpr
    ⟨(card_triple_eq_three_iff.mp hcard).1, hil, hjl⟩, v + t • d, hcut, ?_⟩, ?_⟩
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [inner_add_right, real_inner_smul_right, hi, mul_zero, add_zero]
      exact hv.2 _ (by simp)
    · rw [inner_add_right, real_inner_smul_right, hj, mul_zero, add_zero]
      exact hv.2 _ (by simp)
    · exact heq
  · rwa [hd, neg_pos] at hl

/-- Every pair in a feasible triple has exactly one feasible third label
on the opposite side. -/
theorem opposite_cell (P : SimpleCut p b) {i j k : Label}
    (h : ({i,j,k} : Triple) ∈ cells p b) :
    ∃! l : Label, ({i,j,l} : Triple) ∈ cells p b ∧
      det (p i) (p j) (p k) * det (p i) (p j) (p l) < 0 := by
  obtain ⟨l, hl, hneg⟩ := endpoint_opposite_exists P h
  refine ⟨l, ⟨hl, hneg⟩, ?_⟩
  rintro m ⟨hm, hneg'⟩
  apply same_cell_side P hm hl
  have hpos := mul_pos_of_neg_of_neg hneg' hneg
  rw [mul_mul_mul_comm] at hpos
  exact pos_of_mul_pos_right hpos (mul_self_nonneg _)

end Seven
