module

public import PrismProofs.Seven.Cert.Branches

@[expose] public section

/-! A certified comparison on an entire cell. -/
noncomputable section
open Real
namespace Seven.Cert

def Line.At (l : Line) (s : ℝ) : Prop :=
  (l.lo:ℝ) ≤ (mesh:ℝ)*s ∧ (mesh:ℝ)*s ≤ (l.hi:ℝ)

def Lines.At (L : Lines) (f : Frame ℝ) : Prop :=
  L.x.At (f.x/f.w) ∧ L.y.At (f.y/f.w) ∧ L.z.At (f.z/f.w)

def AngleEnvelopes : Prop :=
  ∀ {l : Line} {neg : Bool} {x s : ℝ}, 0 ≤ rsign neg * x →
    s = 1/(1+rsign neg*x) → l.ok neg = true → l.At s → Majorized l s x

structure Analytic : Prop where
  poly : PolynomialSign
  charts : Charts
  angular : AngleEnvelopes
  weights : RateBound
  localBound : RealLocal

variable {s : Grid} {t : Point} {H x y z : ℝ} {neg : Bool} {L : Lines}

private theorem scaled_test (ps : PolynomialSign) (ht : t.nonneg) (lo hi : ℤ) (w v : Eval s t)
    (h : (lit hi*v.p - lit lo*w.p).ok s = true) :
    (lo:ℝ)*w.v ≤ (hi:ℝ)*v.v :=
  sub_nonneg.mp (ps (((rep_lit s t hi).mul v.proof).sub ((rep_lit s t lo).mul w.proof)) ht h)

theorem Line.at_of_encloses (ps : PolynomialSign) (ht : t.nonneg)
    (l : Line) (v w : Eval s t) (hp : 0 < w.v) (he : l.encloses s v.p w.p = true) :
    l.At (v.v / w.v) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  have ha : (l.lo:ℝ)*w.v ≤ (mesh:ℝ)*v.v :=
    scaled_test ps ht l.lo mesh w v h₁
  have hb : (mesh:ℝ)*v.v ≤ (l.hi:ℝ)*w.v :=
    scaled_test ps ht mesh l.hi v w h₂
  unfold Line.At
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hp).mpr ha,(div_le_iff₀ hp).mpr hb⟩

theorem Lines.at_of_enclose (ps : PolynomialSign) (ht : t.nonneg)
    (L : Lines) (f : Frame (Eval s t)) (hp : 0 < f.w.v)
    (he : L.enclose s (f.map Eval.p) = true) : L.At (f.map Eval.v) := by
  obtain ⟨hxy,hz⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
  exact ⟨L.x.at_of_encloses ps ht f.x f.w hp hx,
    L.y.at_of_encloses ps ht f.y f.w hp hy,L.z.at_of_encloses ps ht f.z f.w hp hz⟩

theorem near_bounds {l : Line} {s : ℝ} {a b : ℤ} (h : l.At s)
    (lo : a*mesh ≤ l.lo*1000000) (hi : l.hi*1000000 ≤ b*mesh) :
    (a:ℝ)/1000000 ≤ s ∧ s ≤ (b:ℝ)/1000000 := by
  have low : (a:ℝ)*mesh ≤ (l.lo:ℝ)*1000000 := by exact_mod_cast lo
  have high : (l.hi:ℝ)*1000000 ≤ (b:ℝ)*mesh := by exact_mod_cast hi
  rcases h with ⟨ha,hb⟩
  norm_num [mesh] at low high ha hb
  constructor <;> linarith

theorem near_local {f : Frame ℝ} (hr : Represents f false H x y z)
    (hl : L.At f) (hn : L.near = true) : localBox x y z := by
  simp only [Lines.near,Bool.and_eq_true_iff,decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨hx,hx'⟩,hy⟩,hy'⟩,hz⟩,hz'⟩ := hn
  obtain ⟨u,v,w⟩ := hl
  rw [hr.ax] at u
  rw [hr.ay] at v
  rw [hr.az,show rsign false = 1 by norm_num [rsign,signed],one_mul] at w
  have a := near_bounds u hx hx'
  have b := near_bounds v hy hy'
  have c := near_bounds w hz hz'
  unfold localBox
  norm_num at a b c ⊢
  exact ⟨a.1,a.2,b.1,b.2,c⟩

theorem major_cost (ha : Analytic) {f : Frame ℝ}
    (hr : Represents f neg H x y z) (hl : L.At f) (hv : L.valid neg = true)
    (r : Row) : r.score x y z * (scale:ℝ)^2 * f.w ≤ cost ik (rates r neg) L f := by
  obtain ⟨hxy,hz⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
  have h1 : rsign false = 1 := by norm_num [rsign,signed]
  apply ha.weights r hr
  · exact ha.angular (by simpa [h1] using hr.ordered.xpos.le)
      (by simpa [h1] using hr.ax) hx hl.1
  · exact ha.angular (by simpa [h1] using hr.ordered.ypos.le)
      (by simpa [h1] using hr.ay) hy hl.2.1
  · exact ha.angular hr.side hr.az hz hl.2.2

theorem bounded_wins (ha : Analytic) (ht : t.nonneg)
    {r : Row} (f : Frame (Eval s t)) (hr : Represents (f.map Eval.v) neg H x y z)
    (hl : L.valid neg = true) (he : L.enclose s (f.map Eval.p) = true)
    (hc : comparison s neg r L (f.map Eval.p) = true) :
    r.wins H x y z := by
  have hv := L.at_of_enclose ha.poly ht f hr.pos he
  have hlb := major_cost ha hr hv hl r
  have hub := comparison_result ha.poly ht neg r L f hr hc
  have hw := lt_of_mul_lt_mul_right (hlb.trans_lt hub) hr.pos.le
  exact Or.inl (lt_of_mul_lt_mul_right hw (sq_nonneg _))

end Seven.Cert
