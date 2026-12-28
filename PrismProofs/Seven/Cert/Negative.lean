module

public import PrismProofs.Seven.Cert.Positive

@[expose] public section

/-! The signed chart. Work homogeneously so the formulas do not require
bounds on H or on the largest angle ratio. -/
noncomputable section
namespace Seven.Cert

theorem charge_neg (H z : ℝ) : charge H (-z) = -(charge H z) := by
  simp only [charge,neg_sq,fee,abs_neg,mul_neg,neg_div]

private theorem frame_negative {H x y z a b d t p e : ℝ}
    (o : Ordered H x y z) (hz : z < 0) (ht : 0 < t) (he : 0 < e)
    (hd : 0 < d) (hp : 0 < p) (hb : 0 < b)
    (ha : H*(p*d)*b = a*t*e) (hd' : t = (1-z)*d) (hp' : e*t = p*d*(1+y)) :
    Represents (negFrame ik a (a+b) d t p e) true H x y z := by
  have hy : 0 < y := by linarith [o.sum]
  have hx := hy.trans_le o.yx
  let f := e-p
  have hf : f*t = p*d*(y+z) := by
    unfold f
    linear_combination hp' - p*hd'
  have hf0 : 0 < f := pos_of_mul_pos_left (hf.symm ▸ mul_pos (mul_pos hp hd) o.sum) ht.le
  let D := f*b*d*t
  let V := p*(d*d+(t-d)*(t-d))*b+a*e*d*t
  let X := f*b*t*t+V
  have hD : 0 < D := by unfold D; positivity
  have hV : V = (x+z)*D := by
    have htd : t-d = -z*d := by linarith only [hd']
    have hal : a*e*d*t = H*p*d*d*b := by linear_combination -d*ha
    unfold V D
    rw [htd,hal,o.form]
    linear_combination -(x+z)*b*d*hf
  have hX : X = (1+x)*D := by
    unfold X
    rw [hV]
    unfold D
    linear_combination f*b*t*hd'
  have hX0 : 0 < X := hX.symm ▸ mul_pos (by positivity) hD
  have htest : f*f*b*t*t - p*V ≤ 0 := by
    have hh : f*f*b*t*t-p*V = (y-x)*p*D := by
      rw [hV]
      unfold D
      linear_combination f*b*t*hf
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr o.yx) hp.le) hD.le
  have ax : X-D = x*D := by linarith only [hX]
  have ay : e*t-p*d = y*(p*d) := by linarith only [hp']
  have az : t-d = (-z)*d := by linarith only [hd']
  have a₁ := branch_eq o.pos (show 0 ≤ X-D by rw [ax]; positivity) hD hp
    (show H*D*p = a*t*t*f*e by unfold D;linear_combination f*t*ha)
  have a₂ := branch_eq o.pos (show 0 ≤ e*t-p*d by rw [ay]; positivity) (mul_pos hp hd) hb ha
  have a₃ := branch_eq o.pos (show 0 ≤ t-d by rw [az]; exact (mul_pos (neg_pos.mpr hz) hd).le)
    hd (mul_pos hb hp) (show H*d*(b*p) = a*t*e by linear_combination ha)
  have f_eq : negFrame ik a (a+b) d t p e =
      ⟨f*f*b*t*t-p*V,X*t*e,D*e*t,X*p*d,X*d*e,
       branch ik (X-D) D (a*t*t*f*e) p,
       branch ik (e*t-p*d) (p*d) (a*t*e) b,
       branch ik (t-d) d (a*t*e) (b*p)⟩ := by
    unfold negFrame
    simp only [add_sub_cancel_left]
    rfl
  rw [f_eq]
  have hn : rsign true = -1 := by norm_num [rsign,signed]
  refine ⟨o,by rw [hn,neg_one_mul];linarith,fun _ => htest,
    mul_pos (mul_pos hX0 ht) he,?_,?_,?_,a₁.1,a₂.1,a₃.1,?_,?_,?_⟩
  · change D*e*t/(X*t*e) = _
    rw [hX]
    field_simp
  · change X*p*d/(X*t*e) = _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -X*hp'
  · change X*d*e/(X*t*e) = _
    rw [hn,neg_one_mul,← sub_eq_add_neg]
    rw [div_eq_div_iff (by positivity) (by linarith)]
    linear_combination -X*e*hd'
  · have h := a₁.2
    rw [show (X-D)/D = x by rw [ax,mul_div_cancel_right₀ _ hD.ne']] at h
    exact h
  · have h := a₂.2
    rw [show (e*t-p*d)/(p*d) = y by rw [ay,mul_div_cancel_right₀ _ (mul_pos hp hd).ne']] at h
    exact h
  · have h := a₃.2
    rw [show (t-d)/d = -z by rw [az,mul_div_cancel_right₀ _ hd.ne'],charge_neg] at h
    rw [hn,neg_one_mul]
    linarith only [h]

theorem negative_frame : NegativeFrames := by
  intro H x y z a c d t p e o hz hc ht he h1 h2 h3
  have hH := o.pos
  have hy : 0 < y := by linarith [o.sum]
  have hz' : 0 < 1-z := by linarith
  have hd := (div_pos_iff_of_pos_right ht).mp (h2.trans_gt (one_div_pos.mpr hz'))
  have hp := (div_pos_iff_of_pos_right he).mp (h3.trans_gt (div_pos hz' (by positivity)))
  have ha := (div_pos_iff_of_pos_right hc).mp (h1.trans_gt (div_pos hH (by positivity)))
  rw [div_eq_div_iff hc.ne' (by positivity)] at h1
  rw [div_eq_div_iff ht.ne' hz'.ne'] at h2
  rw [div_eq_div_iff he.ne' (by positivity)] at h3
  have hd' : t = (1-z)*d := by linarith only [h2]
  have hp' : e*t = p*d*(1+y) := by linear_combination -d*h3 - e*h2
  have h4 : H*(c-a) = a*(1+y) := by linear_combination -h1
  have hb : 0 < c-a := pos_of_mul_pos_right (h4.symm ▸ mul_pos ha (by positivity)) hH.le
  have h5 : H*(p*d)*(c-a) = a*t*e := by linear_combination p*d*h4 - a*hp'
  have hh := frame_negative o hz ht he hd hp hb h5 hd' hp'
  rwa [show a+(c-a) = c by ring] at hh

end Seven.Cert
