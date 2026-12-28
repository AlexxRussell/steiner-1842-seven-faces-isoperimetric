module

public import PrismProofs.Seven.Near.Constants
public import PrismProofs.Seven.SweepChoices
public import PrismProofs.Seven.CornerAlgebra
public import Mathlib.Tactic.Module

@[expose] public section

/-! The two poles and the regular pentagon of side normals. -/
open Finset Real
open scoped InnerProductSpace Matrix
noncomputable section
namespace Seven
open SweepChoices

structure Axes (z e : Space) : Prop where
  zz : ⟪z,z⟫_ℝ = 1
  ee : ⟪e,e⟫_ℝ = 1
  ze : ⟪z,e⟫_ℝ = 0

def point (z e : Space) (φ : ℝ) := cos φ • e + sin φ • tangent z e

def delta : ℝ := 2*theta

def belt (z e : Space) : Finset Space := by
  classical
  exact (range 5).image fun k : ℕ => point z e (k*delta)

def prismNormals (z e : Space) : Finset Space := by
  classical
  exact insert z (insert (-z) (belt z e))

def Regular (p : Label → Space) : Prop :=
  ∃ z e, Axes z e ∧ Set.range p = (prismNormals z e : Set Space)

theorem delta_pos : 0 < delta := by unfold delta theta; linarith [pi_pos]
theorem five_delta : 5*delta = 2*π := by unfold delta theta; ring
theorem sin_delta_pos : 0 < sin delta :=
  sin_pos_of_pos_of_lt_pi delta_pos (by unfold delta theta; linarith [pi_pos])

theorem tan5_cos : tan5 * cos theta = sin theta := by
  have hp : 0 < cos theta := cos_pos_of_mem_Ioo
    ⟨by unfold theta; linarith [pi_pos],by unfold theta; linarith [pi_pos]⟩
  rw [← Near.t_tan,tan_eq_sin_div_cos,div_mul_cancel₀ _ hp.ne']

theorem sin_delta_t : sin delta * tan5 = 1-cos delta := by
  rw [delta,sin_two_mul,cos_two_mul_eq_one_sub,mul_assoc,mul_comm (cos theta),tan5_cos]
  ring

theorem delta_pair :
    (1+tan5^2)*cos delta = 1-tan5^2 ∧ (1+tan5^2)*sin delta = 2*tan5 := by
  have hp := sin_delta_pos
  have hs := sin_sq_add_cos_sq delta
  have h1 : 1 - cos delta = sin delta*tan5 := sin_delta_t.symm
  have h2 : (1+cos delta)*tan5 = sin delta := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_left_comm,← h1]
    linarith
  constructor
  · linear_combination -h1 + tan5*h2
  · linear_combination -tan5*h1 - h2

variable {z e : Space}

theorem Axes.ez (h : Axes z e) : ⟪e,z⟫_ℝ = 0 := by rw [real_inner_comm,h.ze]

private theorem dot (z e : Space) : z.ofLp ⬝ᵥ e.ofLp = ⟪z,e⟫_ℝ := by
  rw [real_inner_comm e z,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem Axes.ww (h : Axes z e) : ⟪tangent z e,tangent z e⟫_ℝ = 1 := by
  rw [← dot,tangent,WithLp.ofLp_toLp,cross_dot_cross,dot,dot,dot,dot,h.zz,h.ee,h.ze,h.ez]
  norm_num

theorem Axes.twice (h : Axes z e) : tangent z (tangent z e) = -e := by
  apply WithLp.ofLp_injective 2
  change z.ofLp ⨯₃ (z.ofLp ⨯₃ e.ofLp) = -e.ofLp
  rw [cross_cross_eq_smul_sub_smul',dot,dot,h.ze,h.zz,zero_smul,one_smul,zero_sub]

theorem Axes.tangent_point (h : Axes z e) (φ : ℝ) :
    tangent z (point z e φ) = cos φ • tangent z e + sin φ • (-e) := by
  rw [← h.twice]
  apply WithLp.ofLp_injective 2
  simp only [tangent, point, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    map_add, map_smul]

theorem Axes.point_orth (h : Axes z e) (φ : ℝ) : ⟪z,point z e φ⟫_ℝ = 0 := by
  rw [point,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    h.ze,tangent_left]
  ring

theorem Axes.point_dot (h : Axes z e) (φ ψ : ℝ) :
    ⟪point z e φ,point z e ψ⟫_ℝ = cos (φ-ψ) := by
  have hw : ⟪tangent z e,e⟫_ℝ = 0 := by rw [real_inner_comm,tangent_right]
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,tangent_right,hw,h.ee,h.ww,cos_sub]
  ring

theorem Axes.rotate (h : Axes z e) (φ : ℝ) : Axes z (point z e φ) :=
  ⟨h.zz,by rw [h.point_dot,sub_self,cos_zero],h.point_orth φ⟩

theorem Axes.add_angle (h : Axes z e) (φ ψ : ℝ) :
    point z (point z e φ) ψ = point z e (φ+ψ) := by
  rw [point, h.tangent_point,point,point,cos_add,sin_add]
  module

theorem point_zero (z e : Space) : point z e 0 = e := by simp [point]

theorem Axes.decomp (h : Axes z e) (x : Space) :
    x = ⟪e,x⟫_ℝ • e + ⟪tangent z e,x⟫_ℝ • tangent z e + ⟪z,x⟫_ℝ • z := by
  let y := x - (⟪e,x⟫_ℝ • e + ⟪tangent z e,x⟫_ℝ • tangent z e + ⟪z,x⟫_ℝ • z)
  have hw : ⟪tangent z e,e⟫_ℝ = 0 := by rw [real_inner_comm,tangent_right]
  have hw' : ⟪tangent z e,z⟫_ℝ = 0 := by rw [real_inner_comm,tangent_left]
  have he : ⟪e,y⟫_ℝ = 0 := by
    simp only [y,inner_sub_right,inner_add_right,real_inner_smul_right,tangent_right,h.ee,h.ez]
    ring
  have hz : ⟪z,y⟫_ℝ = 0 := by
    simp only [y,inner_sub_right,inner_add_right,real_inner_smul_right,tangent_left,h.zz,h.ze]
    ring
  have ht : det z e y = 0 := by
    rw [det_last]
    simp only [y,inner_sub_right,inner_add_right,real_inner_smul_right,hw,hw',h.ww]
    ring
  have hh := CornerAlgebra.det_pair z e y z e y
  rw [ht,h.zz,h.ee,h.ze,he,hz] at hh
  have hy : y = 0 := inner_self_eq_zero.mp (by simpa using hh.symm : ⟪y,y⟫_ℝ = 0)
  exact sub_eq_zero.mp hy

theorem mem_belt {z e x : Space} :
    x ∈ belt z e ↔ ∃ k : ℕ, k < 5 ∧ point z e (k*delta) = x := by
  classical
  simp [belt]

theorem mem_prismNormals {z e x : Space} :
    x ∈ prismNormals z e ↔ x = z ∨ x = -z ∨ x ∈ belt z e := by
  classical
  simp [prismNormals]

theorem Axes.belt_card (h : Axes z e) : (belt z e).card = 5 := by
  classical
  unfold belt
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have hu (k : ℕ) (hk : k ∈ (↑(range 5) : Set ℕ)) :
      0 ≤ k*delta ∧ k*delta < 2*π := by
    have hj' : (k:ℝ) < 5 := by exact_mod_cast mem_range.mp hk
    rw [← five_delta]
    exact ⟨mul_nonneg (by positivity) delta_pos.le,mul_lt_mul_of_pos_right hj' delta_pos⟩
  have hi' := hu i hi
  have hj' := hu j hj
  have hq : cos (i*delta-j*delta) = 1 := by
    rw [← h.point_dot, show point z e (i*delta) = point z e (j*delta) from he,
      h.point_dot,sub_self,cos_zero]
  have ht := (cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < (i:ℝ)*delta-j*delta)
    (by linarith)).mp hq
  exact_mod_cast mul_right_cancel₀ delta_pos.ne' (sub_eq_zero.mp ht)

theorem Axes.belt_axes (h : Axes z e) {x : Space} (hx : x ∈ belt z e) : Axes z x := by
  obtain ⟨k,_,rfl⟩ := mem_belt.mp hx
  exact h.rotate _

theorem Axes.prism_card (h : Axes z e) : (prismNormals z e).card = 7 := by
  classical
  have hz : z ∉ belt z e := fun hz => one_ne_zero (h.zz.symm.trans (h.belt_axes hz).ze)
  have hn : -z ∉ belt z e := by
    intro hx
    have he := (h.belt_axes hx).ze
    rw [inner_neg_right,h.zz] at he
    norm_num at he
  have hne : z ≠ -z := by
    intro hh
    have he := congrArg (fun y : Space => ⟪z,y⟫_ℝ) hh
    change ⟪z,z⟫_ℝ = ⟪z,-z⟫_ℝ at he
    rw [inner_neg_right,h.zz] at he
    norm_num at he
  rw [prismNormals,card_insert_of_notMem (by simp [hne,hz]),card_insert_of_notMem hn,h.belt_card]

end Seven
