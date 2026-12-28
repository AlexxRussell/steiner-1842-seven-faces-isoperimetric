module

public import PrismProofs.Seven.Cert.AngleGraph
public import PrismProofs.Seven.Cert.Series
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Rational upper ordinates of the signed angular curves. -/
noncomputable section
open Real
namespace Seven.Cert

theorem mesh_pos : (0:ℝ) < mesh := by norm_num [mesh]
theorem sc_pos : (0:ℝ) < scale := by norm_num [scale]

theorem sign_not (neg : Bool) : (signed (!neg) : ℝ) = -(signed neg:ℝ) := by
  cases neg <;> norm_num [signed]

private theorem piUpper_sound (neg : Bool) :
    (signed neg:ℝ)*(π/4)*(scale:ℝ) ≤ (piUpper neg:ℝ) := by
  cases neg <;> norm_num [signed,scale,piUpper] <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem smallUpper_sound (a : ℤ) (neg : Bool) (ha : 0 ≤ a) (hb : a ≤ mesh) :
    (signed neg:ℝ)*arctan ((a:ℝ)/mesh)*(scale:ℝ) ≤ (smallUpper a neg:ℝ) := by
  have hm : (0:ℤ) < mesh := by decide
  unfold smallUpper
  split
  · exact atUpper_sound a mesh neg ha hm
  · have hp : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have h := atUpper_sound (mesh-a) (mesh+a) (!neg) (sub_nonneg.mpr hb) (add_pos_of_pos_of_nonneg hm ha)
    rw [sign_not,Int.cast_sub,Int.cast_add] at h
    have he := angle_eq (div_nonneg hp mesh_pos.le)
    unfold curve at he
    have eq : (1:ℝ)-2*(1/(1+(a:ℝ)/mesh)) = -(((mesh:ℝ)-a)/(mesh+a)) := by
      have hm' := mesh_pos
      field_simp
      ring
    rw [eq,arctan_neg] at he
    rw [he,Int.cast_add]
    linarith only [h,piUpper_sound neg]

theorem ordinate_sound (m : ℤ) (neg : Bool) (hm : 0 ≤ m) (hM : m ≤ mesh) :
    (signed neg:ℝ)*curve ((m:ℝ)/mesh)*(scale:ℝ) ≤ (ordinate m neg:ℝ) := by
  let a := mesh-2*m
  have he : (1:ℝ)-2*((m:ℝ)/mesh) = (a:ℝ)/mesh := by
    have hh := mesh_pos
    unfold a
    push_cast
    field_simp
  have hp := piUpper_sound neg
  unfold curve
  rw [he]
  change _ ≤ ((piUpper neg + (if 0 ≤ a then smallUpper a neg else smallUpper (-a) (!neg)) : ℤ):ℝ)
  rw [Int.cast_add]
  split
  · rename_i ha
    have h := smallUpper_sound a neg ha (by unfold a; omega)
    linarith only [h,hp]
  · rename_i ha
    have h := smallUpper_sound (-a) (!neg) (by omega) (by unfold a;omega)
    rw [sign_not,Int.cast_neg,neg_div,arctan_neg] at h
    linarith only [h,hp]

end Seven.Cert
