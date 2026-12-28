module

public import PrismProofs.Seven.Near.Constants

@[expose] public section

/-! A rational, strictly positive remainder on the prism boxes. -/
noncomputable section
open Real Set
namespace Seven.Near

def U (X Y Z : ℝ) := 2*tan5*X+(q+tan5)*(Y+Z)
def V (X Y Z : ℝ) := X*Y+Y*Z+Z*X
def R (X Y Z : ℝ) := d*X+e*(Y+Z)
def N (X Y Z : ℝ) := X^2+Y^2+Z^2

private theorem complete_square {A B D E X Y Z : ℝ}
    (ha : 63/100 ≤ A) (hb : 121/100 ≤ B)
    (hd : D ∈ Icc (227/100) (229/100))
    (he : E ∈ Icc (149/100) (151/100)) (hn : 0 < N X Y Z) :
    0 < A*X^2+B*(Y^2+Z^2)+D*Y*Z+E*X*(Y+Z) := by
  have he2 := pow_le_pow_left₀ (by linarith [he.1]) he.2 2
  have hx : 2/100 ≤ A-1/2 := by linarith
  have hs : 2/100 ≤ (2*B+D)/4-E^2/2 := by linarith [hd.1]
  have hu : 2/100 ≤ (2*B-D)/4 := by linarith [hd.2]
  unfold N at hn
  linarith only [hn,sq_nonneg (X+E*(Y+Z)),sq_nonneg Y,sq_nonneg Z,
    mul_le_mul_of_nonneg_right hx (sq_nonneg X),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (Y+Z)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (Y-Z))]

private theorem bounds_mul {a b c d x y : ℝ} (h : x ∈ Icc a b) (h' : y ∈ Icc c d)
    (hp : 0 ≤ a) (hq : 0 ≤ c) : x*y ∈ Icc (a*c) (b*d) :=
  ⟨mul_le_mul h.1 h'.1 hq (hp.trans h.1),
    mul_le_mul h.2 h'.2 (hq.trans h'.1) (hp.trans (h.1.trans h.2))⟩

variable {X Y Z : ℝ}

theorem perturbedL (hx : |X| ≤ 1/10000) (hy : |Y| ≤ 1/10000) (hz : |Z| ≤ 1/10000) :
    L+R X Y Z ∈ Icc (1426/1000) (1427/1000) := by
  have hd : |d| ≤ 1068/10000 := abs_le.mpr
    ⟨by linarith [d_range.1],by linarith [d_range.2]⟩
  have he : |e| ≤ 2023/10000 := abs_le.mpr
    ⟨by linarith [e_range.1],by linarith [e_range.2]⟩
  have h1 : |d*X| ≤ (1068/10000)*(1/10000) := by rw [abs_mul]; gcongr
  have h2 : |e*(Y+Z)| ≤ (2023/10000)*(2/10000) := by
    rw [abs_mul]
    have hh : |Y+Z| ≤ 2/10000 := by linarith [abs_add_le Y Z]
    gcongr
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  unfold R
  constructor <;> linarith [h3.1,h3.2,h4.1,h4.2,L_range.1,L_range.2]

theorem remainder (hx : |X| ≤ 1/10000) (hy : |Y| ≤ 1/10000) (hz : |Z| ≤ 1/10000)
    (hn : 0 < N X Y Z) :
    0 < (79/100)*N X Y Z+U X Y Z*R X Y Z+(L+R X Y Z)*V X Y Z := by
  have qt : q+tan5 ∈ Icc (21028/10000) (21031/10000) := by
    constructor <;> linarith [q_range.1,q_range.2,t_range.1,t_range.2]
  have dd : -d ∈ Icc (1067/10000) (1068/10000) :=
    ⟨by linarith [d_range.2],by linarith [d_range.1]⟩
  have dd1 := bounds_mul t_range dd (by norm_num) (by norm_num)
  have dd2 := bounds_mul qt dd (by norm_num) (by norm_num)
  have ee1 := bounds_mul t_range e_range (by norm_num) (by norm_num)
  have ee2 := bounds_mul qt e_range (by norm_num) (by norm_num)
  have h := perturbedL hx hy hz
  have ha : 63/100 ≤ 79/100+2*tan5*d := by linarith [dd1.2]
  have hb : 121/100 ≤ 79/100+(q+tan5)*e := by linarith [ee2.1]
  have hd : L+R X Y Z+2*(q+tan5)*e ∈ Icc (227/100) (229/100) := by
    constructor <;> linarith [h.1,h.2,ee2.1,ee2.2]
  have he : L+R X Y Z+2*tan5*e+(q+tan5)*d ∈ Icc (149/100) (151/100) := by
    constructor <;> linarith [h.1,h.2,ee1.1,ee1.2,dd2.1,dd2.2]
  have hs := complete_square ha hb hd he hn
  unfold N U R V
  unfold R at hs
  linarith only [hs]

end Seven.Near
