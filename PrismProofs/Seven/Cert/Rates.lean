module

public import PrismProofs.Seven.Cert.Meaning
public import PrismProofs.Seven.Near.Constants
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The four marked rows have exact weights. The remaining row uses
one-sided rational bounds, with the last weight reversed when z is negative. -/
noncomputable section
open Real
namespace Seven.Cert

private theorem root5 :
    2.236067977499789696409 ≤ √(5:ℝ) ∧ √(5:ℝ) ≤ 2.236067977499789696410 := by
  have h := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

private theorem tight_t : tan5 ≤ 0.726542528005360885897 := by
  nlinarith only [root5.1,Near.t_sq,Near.t_pos]

private theorem pole_k : (3*tan5 - 2*theta*priceA - π*priceB) * (scale:ℝ) ≤
    -93834768285665411 := by
  have h : 8.6-2.2*2.236067977499789696410 ≤ 8.6-2.2*√(5:ℝ) := by
    linarith only [root5.2]
  have hb := mul_le_mul pi_gt_d20.le h (by norm_num) pi_pos.le
  norm_num [priceA,priceB,theta,scale]
  linarith only [hb,tight_t]

private theorem pole_x : (2*priceB)*(scale:ℝ) ≤ 55278640450004207 := by
  norm_num [priceB,scale]
  linarith only [root5.1]

private theorem pole_y : (priceA+priceB)*(scale:ℝ) ≤ 50557280900008413 := by
  norm_num [priceA,priceB,scale]
  linarith only [root5.1]

private theorem pole_z : 50557280900008412 ≤ (priceA+priceB)*(scale:ℝ) := by
  norm_num [priceA,priceB,scale]
  linarith only [root5.2]

def weighted (w : Rates) (x y z : ℝ) :=
  -(w.k:ℝ) + w.x * arctan x + w.y * arctan y + w.z * arctan z

theorem score_le {H x y z : ℝ} {neg : Bool} {f : Frame ℝ}
    (h : Represents f neg H x y z) (r : Row) :
    r.score x y z * (scale:ℝ) ≤ weighted (rates r neg) x y z := by
  cases r
  case pole =>
    have hy : 0 < y := by linarith [h.ordered.sum,h.ordered.zy]
    have hx : 0 < x := hy.trans_le h.ordered.yx
    have px := mul_le_mul_of_nonneg_right pole_x (arctan_pos.mpr hx).le
    have py := mul_le_mul_of_nonneg_right pole_y (arctan_pos.mpr hy).le
    have hz := h.side
    have pk := pole_k
    cases neg
    · norm_num [rsign,signed] at hz
      have pz := mul_le_mul_of_nonneg_right pole_y (arctan_nonneg.mpr hz)
      norm_num [weighted,rates,Row.score,poleRow,scale] at pk px py pz ⊢
      linarith only [pk,px,py,pz]
    · norm_num [rsign,signed] at hz
      have hn : arctan z ≤ 0 := by
        rw [← arctan_zero]
        exact arctan_strictMono.monotone hz
      have pz := mul_le_mul_of_nonpos_right pole_z hn
      norm_num [weighted,rates,Row.score,poleRow,scale] at pk px py pz ⊢
      linarith only [pk,px,py,pz]
  all_goals
    apply le_of_eq
    norm_num [Row.score,markRow,price,bonus,weighted,rates,scale]
    ring

private theorem price_line {W : ℝ} (hW : 0 < W) {l : Line} {s a : ℝ} (w : ℤ)
    (hw : 0 ≤ w) (h : Majorized l (s/W) a) :
    ((w:ℝ)*arctan a)*(scale:ℝ)*W ≤ (w:ℝ)*((l.c:ℝ)*W+(l.d:ℝ)*s) := by
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  have h1 := mul_le_mul_of_nonneg_right h hW.le
  rw [add_mul,mul_assoc (l.d:ℝ),div_mul_cancel₀ _ hW.ne'] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 hw']

theorem rate_bound : RateBound := by
  intro H x y z neg f L r h ha hb hc
  have hp : 0 ≤ (rates r neg).x ∧ 0 ≤ (rates r neg).y ∧ 0 ≤ (rates r neg).z := by
    cases r <;> cases neg <;> decide
  have hw := h.pos
  have hscale : (0:ℝ) < scale := by norm_num [scale]
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (score_le h r) hscale.le) hw.le
  have hx := price_line hw _ hp.1 ha
  have hy := price_line hw _ hp.2.1 hb
  have hz := price_line hw _ hp.2.2 hc
  simp only [cost,ik,Int.cast_mul,Int.cast_neg]
  unfold weighted at hs
  linarith only [hs,hx,hy,hz]

end Seven.Cert
