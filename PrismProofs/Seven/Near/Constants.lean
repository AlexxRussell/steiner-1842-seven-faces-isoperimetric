module

public import PrismProofs.Seven.Near.Scalar

@[expose] public section

/-! The exact point of tangency and its supporting prices. -/
noncomputable section
open Real Set
namespace Seven.Near

def q := 1 / tan5
def d := dg q
def e := dg tan5
def L := 3 * g tan5

theorem sqrt5_range : √(5:ℝ) ∈ Icc (22360679/10000000) (22360680/10000000) := by
  have he := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

theorem t_sq : tan5^2 = 5-2*√5 :=
  sq_sqrt (by linarith [sqrt5_range.2])

theorem t_range : tan5 ∈ Icc (726542/1000000) (726543/1000000) := by
  have ht : 0 ≤ tan5 := sqrt_nonneg _
  have he := t_sq
  constructor <;> nlinarith [sqrt5_range.1,sqrt5_range.2]

theorem t_pos : 0 < tan5 := by linarith [t_range.1]

theorem q_range : q ∈ Icc (137638/100000) (137639/100000) := by
  constructor
  · exact (le_div_iff₀ t_pos).mpr (by linarith [t_range.2])
  · exact (div_le_iff₀ t_pos).mpr (by linarith [t_range.1])

theorem q_pos : 0 < q := by linarith [q_range.1]

theorem t_tan : tan theta = tan5 := by
  have hθ : 0 < theta := div_pos pi_pos (by norm_num)
  have hu : theta < π/2 := by unfold theta; linarith [pi_pos]
  have hp := tan_pos_of_pos_of_lt_pi_div_two hθ hu
  have c5 : cos theta = (1+√5)/4 := cos_pi_div_five
  have hc : 0 < cos theta := by rw [c5]; positivity
  have hj : (cos theta)^2 = (3+√5)/8 := by
    rw [c5]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have he : (tan theta)^2 = tan5^2 := by
    rw [tan_eq_sin_div_cos, div_pow,div_eq_iff (sq_pos_of_pos hc).ne',t_sq]
    nlinarith [sin_sq_add_cos_sq theta,sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
      congrArg (fun a : ℝ => √5*a) hj]
  nlinarith [t_pos]

theorem atan_t : arctan tan5 = theta := by
  rw [← t_tan]
  unfold theta
  exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])

theorem atan_q : arctan q = π/2-theta := by
  rw [q,one_div,arctan_inv_of_pos t_pos,atan_t]

theorem priceX : 2*priceB = 5+tan5^2 := by
  rw [t_sq]; unfold priceB; ring

theorem priceY : priceA+priceB = 4+2*tan5^2 := by
  rw [t_sq]; unfold priceA priceB; ring

theorem base_g : g q + g tan5 + g tan5 = L := by
  have ht := t_pos
  unfold q L g J
  field_simp
  ring

theorem base_value : J tan5 * L = poleRow q tan5 tan5 := by
  unfold poleRow
  rw [atan_q,atan_t]
  unfold L g
  have ht := Jpos tan5
  field_simp
  ring

theorem stationary_x : J tan5 * d + 2*tan5*L = (2*priceB)/J q := by
  rw [priceX]
  have ht := t_pos
  unfold d L dg g J q
  field_simp
  ring

theorem stationary_y : J tan5 * e + (q+tan5)*L = (priceA+priceB)/J tan5 := by
  rw [priceY]
  have ht := t_pos
  unfold e L dg g J q
  field_simp
  ring

theorem d_range : d ∈ Icc (-1068/10000) (-1067/10000) := by
  have h1 := pow_le_pow_left₀ (by norm_num) q_range.1 2
  have h2 := pow_le_pow_left₀ q_pos.le q_range.2 2
  have h3 := pow_le_pow_left₀ (Jpos _).le (Jmono (by norm_num) q_range.1) 2
  have h4 := pow_le_pow_left₀ (Jpos _).le (Jmono q_pos.le q_range.2) 2
  have hp := sq_pos_of_pos (Jpos q)
  unfold d dg
  norm_num [J] at h1 h2 h3 h4
  constructor
  · rw [le_div_iff₀ hp]
    unfold J
    linarith
  · rw [div_le_iff₀ hp]
    unfold J
    linarith

theorem e_range : e ∈ Icc (2022/10000) (2023/10000) := by
  have h1 := pow_le_pow_left₀ (by norm_num) t_range.1 2
  have h2 := pow_le_pow_left₀ t_pos.le t_range.2 2
  have h3 := pow_le_pow_left₀ (Jpos _).le (Jmono (by norm_num) t_range.1) 2
  have h4 := pow_le_pow_left₀ (Jpos _).le (Jmono t_pos.le t_range.2) 2
  have hp := sq_pos_of_pos (Jpos tan5)
  unfold e dg
  norm_num [J] at h1 h2 h3 h4
  constructor
  · rw [le_div_iff₀ hp]
    unfold J
    linarith
  · rw [div_le_iff₀ hp]
    unfold J
    linarith

theorem L_range : L ∈ Icc (14265/10000) (14267/10000) := by
  have h1 := Jmono (by norm_num) t_range.1
  have h2 := Jmono t_pos.le t_range.2
  unfold L g
  rw [← mul_div_assoc]
  norm_num [J] at h1 h2
  constructor
  · rw [le_div_iff₀ (Jpos tan5)]
    unfold J
    linarith [t_range.1]
  · rw [div_le_iff₀ (Jpos tan5)]
    unfold J
    linarith [t_range.2]

end Seven.Near
