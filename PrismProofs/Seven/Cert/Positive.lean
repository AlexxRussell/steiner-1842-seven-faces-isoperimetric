module

public import PrismProofs.Seven.Cert.Charts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Clearing the denominators of one charge, and the nonnegative chart. -/
noncomputable section
namespace Seven.Cert

theorem branch_eq {H n d g h : ℝ} (hH : 0 < H) (hn : 0 ≤ n) (hd : 0 < d)
    (hh : 0 < h) (he : H*d*h = g) :
    (branch ik n d g h).Valid ∧ charge H (n/d) = (branch ik n d g h).value := by
  have hg : 0 < g := he ▸ mul_pos (mul_pos hH hd) hh
  let J := (n*n+d*d)*h
  let D := H/(1+(n/d)^2)
  have hj : 0 < J := mul_pos (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hd hd)) hh
  have hx : J * D = g*d := by
    unfold J D
    rw [← he]
    field_simp
    ring
  have hn' : J*(90*D*(n/d)) = 90*g*n := by
    rw [← mul_assoc,mul_left_comm J,hx]
    field_simp
  have ht : J*(50+(10*(n/d)+21)*D) = 50*J + g*(10*n+21*d) := by
    rw [mul_add,mul_left_comm J _ D,hx]
    field_simp
  constructor
  · constructor
    · change 0 < ik 90 * J
      exact mul_pos (by norm_num [ik]) hj
    · change 0 < ik 50 * J + g*(ik 10*n+ik 21*d)
      norm_num only [ik,Int.cast_ofNat]
      positivity
    · change 0 ≤ ik 90 * g*n
      norm_num only [ik,Int.cast_ofNat]
      positivity
  · unfold charge fee
    rw [abs_of_nonneg (div_nonneg hn hd.le), ← mul_div_mul_left _ _ hj.ne',
      mul_max_of_nonneg _ _ hj.le,hn',ht,mul_comm J 90]
    simp only [Branch.value,branch,ik,J]
    norm_num

theorem parameter_pos {p P x : ℝ} (hP : 0 < P) (hx : 0 ≤ x)
    (he : p/P = 1/(1+x)) : 0 < p ∧ P-p = x*p := by
  have h : 0 < 1+x := by positivity
  have hp := (div_pos_iff_of_pos_right hP).mp (he.trans_gt (one_div_pos.mpr h))
  rw [div_eq_div_iff hP.ne' h.ne'] at he
  exact ⟨hp,by linarith⟩

theorem positive_frame : PositiveFrames := by
  intro H x y z p P q Q r R o hz hP hQ hR h1 h2 h3
  have hy := hz.trans o.zy
  have hx := hy.trans o.yx
  obtain ⟨hp,he⟩ := parameter_pos hP hx h1
  obtain ⟨hq,hf⟩ := parameter_pos hQ hy h2
  obtain ⟨hr,hg⟩ := parameter_pos hR hz h3
  let G := (P-p)*(Q-q)*r + (P-p)*q*(R-r) + p*(Q-q)*(R-r) - p*q*r
  have eg : G = H*p*q*r := by
    unfold G
    rw [he,hf,hg,o.form]
    ring
  have a := branch_eq o.pos (show 0 ≤ P-p by rw [he];positivity) hp (mul_pos hq hr)
    (show H*p*(q*r) = G by rw [eg];ring)
  have b := branch_eq o.pos (show 0 ≤ Q-q by rw [hf];positivity) hq (mul_pos hp hr)
    (show H*q*(p*r) = G by rw [eg];ring)
  have c := branch_eq o.pos (show 0 ≤ R-r by rw [hg];positivity) hr (mul_pos hp hq)
    (show H*r*(p*q) = G by rw [eg];ring)
  refine ⟨o,by simpa [rsign,signed] using hz,by simp,?_,?_,?_,?_,a.1,b.1,c.1,?_,?_,?_⟩
  · change 0 < P*Q*R
    positivity
  · change p*Q*R/(P*Q*R) = _
    rw [← h1]
    field_simp
  · change P*q*R/(P*Q*R) = _
    rw [← h2]
    field_simp
  · change P*Q*r/(P*Q*R) = _
    rw [show rsign false = 1 by norm_num [rsign,signed],one_mul,← h3]
    field_simp
  · have hh := a.2
    rw [show (P-p)/p = x by rw [he,mul_div_cancel_right₀ _ hp.ne']] at hh
    exact hh
  · have hh := b.2
    rw [show (Q-q)/q = y by rw [hf,mul_div_cancel_right₀ _ hq.ne']] at hh
    exact hh
  · have hh := c.2
    rw [show (R-r)/r = z by rw [hg,mul_div_cancel_right₀ _ hr.ne']] at hh
    rw [show rsign false = 1 by norm_num [rsign,signed],one_mul]
    exact hh

end Seven.Cert
