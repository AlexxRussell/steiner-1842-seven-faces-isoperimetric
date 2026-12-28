module

public import PrismProofs.Seven.Cert.Eval

@[expose] public section

/-! Reading a successful denominator test. On the negative wing either
denominator yields a lower bound. -/
noncomputable section
namespace Seven.Cert

variable {s : Grid} {t : Point}

theorem chosen_max (ps : PolynomialSign) (ht : t.nonneg)
    (f : Branch (Eval s t)) (k : P → Bool) (h : selectMax s (f.map Eval.p) k = true) :
    ∃ d : Eval s t, k d.p = true ∧ d.v = max f.raw.v f.cap.v := by
  unfold selectMax at h
  split at h
  · rename_i hc
    exact ⟨f.raw,h,(max_eq_left (f.cap.le f.raw ps ht hc)).symm⟩
  · split at h
    · rename_i hc
      exact ⟨f.cap,h,(max_eq_right (f.raw.le f.cap ps ht hc)).symm⟩
    · obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp h
      rcases le_total f.raw.v f.cap.v with hv|hv
      · exact ⟨f.cap,hc,(max_eq_right hv).symm⟩
      · exact ⟨f.raw,hr,(max_eq_left hv).symm⟩

theorem chosen_last (ps : PolynomialSign) (ht : t.nonneg) (neg : Bool)
    (f : Branch (Eval s t)) (hf : (f.map Eval.v).Valid) (k : P → Bool)
    (h : selectLast s neg (f.map Eval.p) k = true) :
    ∃ d : Eval s t, k d.p = true ∧ 0 < d.v ∧
      rsign neg * (f.num.v / d.v) ≤ rsign neg * (f.map Eval.v).value := by
  cases neg
  · obtain ⟨d,hd,he⟩ := chosen_max ps ht f k h
    refine ⟨d,hd,by rw [he]; exact lt_max_of_lt_left hf.raw,?_⟩
    rw [he]
    exact le_rfl
  · have he : rsign true = -1 := by norm_num [rsign,signed]
    have hb : k f.raw.p = true ∨ k f.cap.p = true := Bool.or_eq_true_iff.mp h
    rw [he]
    rcases hb with hv|hv
    · refine ⟨f.raw,hv,hf.raw,?_⟩
      rw [neg_one_mul,neg_one_mul,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hf.num hf.raw (le_max_left _ _)
    · refine ⟨f.cap,hv,hf.cap,?_⟩
      rw [neg_one_mul,neg_one_mul,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hf.num hf.cap (le_max_right _ _)

theorem margin_eq (neg : Bool) (f : Frame ℝ) (u a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    margin ik neg f u a b c =
    ((scale:ℝ)^2*(f.a.num/a+f.b.num/b+rsign neg*(f.c.num/c))*f.w-u)*(a*b*c) := by
  simp only [margin,ik,Int.cast_mul,rsign]
  field_simp

theorem margin_result {H x y z a b c : ℝ} {f : Frame ℝ} {neg : Bool}
    (hr : Represents f neg H x y z) (u : ℝ)
    (ha : a = max f.a.raw f.a.cap) (hb : b = max f.b.raw f.b.cap)
    (hc : 0 < c) (hd : rsign neg * (f.c.num/c) ≤ rsign neg * f.c.value)
    (hg : 0 < margin ik neg f u a b c) :
    u < total H x y z * (scale:ℝ)^2 * f.w := by
  subst a b
  have hp := lt_max_of_lt_left (c := f.a.cap) hr.va.raw
  have hq := lt_max_of_lt_left (c := f.b.cap) hr.vb.raw
  rw [margin_eq _ _ _ _ _ _ hp hq hc] at hg
  have hpq := mul_pos (mul_pos hp hq) hc
  have hv := sub_pos.mp (pos_of_mul_pos_left hg hpq.le)
  unfold total
  rw [hr.ga,hr.gb,hr.gc,mul_comm (_ + _ + _) ((scale:ℝ)^2)]
  exact hv.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hd _) (sq_nonneg _)) hr.pos.le)

theorem comparison_result (ps : PolynomialSign) (ht : t.nonneg)
    (neg : Bool) (r : Row) (L : Lines) (f : Frame (Eval s t)) {H x y z : ℝ}
    (hr : Represents (f.map Eval.v) neg H x y z)
    (h : comparison s neg r L (f.map Eval.p) = true) :
    cost ik (rates r neg) L (f.map Eval.v) < total H x y z * (scale:ℝ)^2 * f.w.v := by
  let u := cost Eval.const (rates r neg) L f
  unfold comparison at h
  dsimp only at h
  obtain ⟨a,ha,ea⟩ := chosen_max ps ht f.a _ h
  obtain ⟨b,hb,eb⟩ := chosen_max ps ht f.b _ ha
  obtain ⟨c,hc,hc',ec⟩ := chosen_last ps ht neg f.c hr.vc _ hb
  have hv := (margin Eval.const neg f u a b c).pos ps ht hc
  rw [margin_v] at hv
  exact margin_result hr u.v ea eb hc' ec hv

end Seven.Cert
