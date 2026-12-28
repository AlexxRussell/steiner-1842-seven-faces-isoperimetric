module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PrismProofs.Seven.Prices
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! One-variable estimates for the two intervals about the regular prism. -/

noncomputable section
open Real Set
namespace Seven.Near

def J (x : ℝ) := 1+x^2
def g (x : ℝ) := x / J x
def dg (x : ℝ) := (1-x^2)/(J x)^2

theorem Jpos (x : ℝ) : 0 < J x := by unfold J; positivity

theorem Jmono {x y : ℝ} (h : 0 ≤ x) (he : x ≤ y) : J x ≤ J y :=
  add_le_add_right (pow_le_pow_left₀ h he 2) _

structure Band (l h m e : ℝ) : Prop where
  lo : 0 < l
  hi : l ≤ h
  mpos : 0 ≤ m
  epos : 0 ≤ e
  curve : m*(J h)^2 ≤ l
  rational : 0 ≤ l^3-3*h+e*(J l)^3
  free : (10*h+21)*(1529/1000) ≤ 40*J l

theorem bandX : Band (13762/10000) (13766/10000) (163/1000) (64/1000) := by
  constructor <;> norm_num [J]

theorem bandY : Band (7264/10000) (7267/10000) (310/1000) (505/1000) := by
  constructor <;> norm_num [J]

variable {l h m e c x H w : ℝ}

theorem Band.uncapped (b : Band l h m e) (hx : x ∈ Icc l h)
    (hp : 0 < H) (he : H ≤ 1529/1000) : charge H x = H*g x := by
  have x0 := b.lo.trans_le hx.1
  have hc : (10*x+21)*H ≤ 40*J x := calc
    _ ≤ (10*h+21)*(1529/1000) := by
      have := hx.2
      have h0 := x0.trans_le hx.2
      gcongr
    _ ≤ 40*J l := b.free
    _ ≤ 40*J x := mul_le_mul_of_nonneg_left (Jmono b.lo.le hx.1) (by norm_num)
  have hd : 50 + (10*|x|+21)*(H/J x) ≤ 90 := by
    rw [abs_of_pos x0,← mul_div_assoc]
    linarith [(div_le_iff₀ (Jpos x)).mpr hc]
  unfold charge fee g
  change 90 * (H / J x) * x / max 90 (50 + (10*|x|+21)*(H/J x)) = _
  rw [max_eq_left hd]
  ring

theorem Band.rational_lower (b : Band l h m e) (hc : c ∈ Icc l h)
    (hx : x ∈ Icc l h) : g c + dg c * (x-c) - e*(x-c)^2 ≤ g x := by
  have e1 := Jpos c
  have e2 := Jpos x
  have he : g x = g c + dg c * (x-c) +
      (((c^2-1)*x-2*c)/((J c)^2*J x))*(x-c)^2 := by
    unfold g dg
    field_simp
    unfold J
    ring
  have hl : l^3 ≤ c^2*x := by
    have hp := b.lo
    have hx' := hx.1
    have hc' := hc.1
    rw [pow_succ]
    gcongr
  have hj : (J l)^3 ≤ (J c)^2*J x := by
    have hlc := Jmono b.lo.le hc.1
    have hlx := Jmono b.lo.le hx.1
    have hj := Jpos l
    rw [pow_succ]
    gcongr
  have hq : -e ≤ ((c^2-1)*x-2*c)/((J c)^2*J x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hj b.epos,b.rational,hc.2,hx.2]
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (x-c))]

private def diff (c m u : ℝ) := arctan c + (u-c)/J c - m*(u-c)^2-arctan u
private def dd (c m u : ℝ) := (u-c)*((u+c)/(J c*J u)-2*m)

private theorem diff_hasDeriv (c m u : ℝ) : HasDerivAt (diff c m) (dd c m u) u := by
  have h := (hasDerivAt_id' u).sub_const c
  have hc := Jpos c
  have hu := Jpos u
  have hh := (((h.div_const (J c)).const_add (arctan c)).sub
    ((h.pow 2).const_mul m)).sub (hasDerivAt_arctan u)
  have he : dd c m u = 1/J c - m*((↑(2:ℕ) : ℝ)*(u-c)^((2:ℕ)-1)*1) - 1/(1+u^2) := by
    unfold dd J
    norm_num
    field_simp
    ring
  rw [he]
  exact hh

theorem Band.angular_upper (b : Band l h m e) (hc : c ∈ Icc l h)
    (hx : x ∈ Icc l h) :
    arctan x ≤ arctan c + (x-c)/J c - m*(x-c)^2 := by
  have hd (u : ℝ) (hu : u ∈ Icc l h) : 0 ≤ (u+c)/(J c*J u)-2*m := by
    refine sub_nonneg.mpr ((le_div_iff₀ (mul_pos (Jpos c) (Jpos u))).mpr ?_)
    have c0 := b.lo.trans_le hc.1
    have u0 := b.lo.trans_le hu.1
    have hj : J c*J u ≤ (J h)^2 := by
      rw [sq]
      exact mul_le_mul (Jmono c0.le hc.2) (Jmono u0.le hu.2) (Jpos u).le (Jpos h).le
    linarith [mul_le_mul_of_nonneg_left hj b.mpos,b.curve,hc.1,hu.1]
  have cont : Continuous (diff c m) := continuous_iff_continuousAt.mpr
    fun u => (diff_hasDeriv c m u).continuousAt
  have hle : diff c m c ≤ diff c m x := by
    rcases lt_trichotomy c x with h|h|h
    · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (diff c m) (dd c m)
        h cont.continuousOn (fun v _ => diff_hasDeriv c m v)
      have hp : 0 ≤ dd c m u :=
        mul_nonneg (sub_nonneg.mpr hu.1.le)
          (hd u ⟨hc.1.trans hu.1.le,hu.2.le.trans hx.2⟩)
      rw [he,le_div_iff₀ (sub_pos.mpr h)] at hp
      linarith
    · rw [h]
    · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (diff c m) (dd c m)
        h cont.continuousOn (fun v _ => diff_hasDeriv c m v)
      have hp : dd c m u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2.le)
          (hd u ⟨hx.1.trans hu.1.le,hu.2.le.trans hc.2⟩)
      rw [he,div_le_iff₀ (sub_pos.mpr h)] at hp
      linarith
  simp only [diff,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero] at hle
  exact sub_nonneg.mp hle

theorem Band.scalar (b : Band l h m e) (hc : c ∈ Icc l h)
    (hx : x ∈ Icc l h) (hp : 0 < H) (he : H ≤ 1529/1000)
    (hw : 0 ≤ w) (hb : 79/100 ≤ m*w - (1529/1000)*e) :
    H*(g c + dg c*(x-c)) - w*(arctan c+(x-c)/J c) + (79/100)*(x-c)^2 ≤
    charge H x - w*arctan x := by
  rw [b.uncapped hx hp he]
  have he' : 79/100 ≤ m*w-H*e :=
    hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right he b.epos) _)
  linarith only [mul_le_mul_of_nonneg_left (b.rational_lower hc hx) hp.le,
    mul_le_mul_of_nonneg_left (b.angular_upper hc hx) hw,
    mul_le_mul_of_nonneg_right he' (sq_nonneg (x-c))]

end Seven.Near
