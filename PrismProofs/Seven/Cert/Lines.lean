module

public import PrismProofs.Seven.Cert.Ordinate
public import PrismProofs.Seven.Cert.Error
public import PrismProofs.Seven.Cert.Leaf

@[expose] public section

/-! Soundness of the integer endpoint tests and the two affine
envelopes. All computations at the endpoints are exact. -/
open Real Set
noncomputable section
namespace Seven.Cert

def coord (i : ℤ) := (i:ℝ)/(mesh:ℝ)
def value (neg : Bool) (s : ℝ) := (signed neg:ℝ) * curve s * (scale:ℝ)
def affine (l : Line) (s : ℝ) := (l.c:ℝ)+(l.d:ℝ)*s
def Line.quad (l : Line) (neg : Bool) : ℤ :=
  if (if neg then decide (2*l.lo ≥ mesh) else decide (2*l.hi ≤ mesh)) then 0 else 2
def envelope (l : Line) (neg : Bool) (s : ℝ) :=
  let m := coord l.mid
  value neg m + (signed neg:ℝ)*slope m*(s-m)*(scale:ℝ) +
    (l.quad neg:ℝ)*(scale:ℝ)*(s-m)^2

variable {l : Line} {neg : Bool} {k : ℤ} {s a b : ℝ}

theorem coord_le {i j : ℤ} (h : i ≤ j) : coord i ≤ coord j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) mesh_pos.le

theorem coord_left (h : 2*k ≤ mesh) : coord k ≤ 1/2 := by
  have h' : (2:ℝ)*k ≤ mesh := by exact_mod_cast h
  exact (div_le_iff₀ mesh_pos).mpr (by linarith)

theorem coord_right (h : mesh ≤ 2*k) : 1/2 ≤ coord k := by
  have h' : (mesh:ℝ) ≤ 2*k := by exact_mod_cast h
  exact (le_div_iff₀ mesh_pos).mpr (by linarith)

private theorem between_line (g : ℝ → ℝ) (hs : s ∈ Icc a b)
    (ha : g a ≤ affine l a) (hb : g b ≤ affine l b)
    (h : (b-a)*g s ≤ (b-s)*g a + (s-a)*g b) :
    g s ≤ affine l s := by
  rcases (hs.1.trans hs.2).eq_or_lt with e|e
  · rw [hs.1.antisymm (hs.2.trans e.ge)] at ha
    exact ha
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  apply (h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.1)))).trans
  unfold affine
  exact le_of_eq (by ring)

private theorem chord_end (lo : 0 ≤ k) (hi : k ≤ mesh)
    (h : ordinate k neg * mesh ≤ l.c*mesh + l.d*k) :
    value neg (coord k) ≤ affine l (coord k) := by
  have hh : (ordinate k neg:ℝ)*mesh ≤ (l.c:ℝ)*mesh + (l.d:ℝ)*k := by exact_mod_cast h
  refine le_trans (ordinate_sound k neg lo hi) ?_
  unfold affine coord
  apply le_of_mul_le_mul_right _ mesh_pos
  rwa [add_mul,mul_assoc,div_mul_cancel₀ _ mesh_pos.ne']

theorem chord_sound (lo : 0 ≤ l.lo) (hl : l.lo ≤ l.hi) (hi : l.hi ≤ mesh)
    (h : l.chordOK neg = true) (hs : s ∈ Icc (coord l.lo) (coord l.hi)) :
    value neg s ≤ affine l s := by
  simp only [Line.chordOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hh,_⟩,h1⟩,h2⟩ := h
  apply between_line (value neg) hs (chord_end lo (hl.trans hi) h1)
    (chord_end (lo.trans hl) hi h2)
  cases neg
  · have h₁ : mesh ≤ 2*l.lo := by simpa using hh
    have hv := mul_le_mul_of_nonneg_right (angle_chord hs (coord_right h₁)) sc_pos.le
    simp only [value,show (signed false:ℝ) = 1 by norm_num [signed],one_mul]
    linarith only [hv]
  · have h₁ : 2*l.hi ≤ mesh := by simpa using hh
    have hv := mul_le_mul_of_nonneg_right (angle_chord_rev hs (coord_left h₁)) sc_pos.le
    simp only [value,show (signed true:ℝ) = -1 by norm_num [signed],neg_one_mul]
    linarith only [hv]

private theorem rescale {O S R M k m u c d : ℝ} (hM : 0 < M)
    (h : (O*M^2+R*S*(k-m)^2)*(m*m+(M-m)*(M-m)) + u*S*M^3*(m-k) ≤
      (c*M+d*k)*M*(m*m+(M-m)*(M-m))) :
    O + u*slope (m/M)*(k/M-m/M)*S + R*S*(k/M-m/M)^2 ≤ c+d*(k/M) := by
  have hj : 0 < m*m+(M-m)*(M-m) := by
    nlinarith only [sq_pos_of_pos hM,sq_nonneg (2*m-M)]
  generalize hJ : m*m+(M-m)*(M-m) = J at h hj
  have hs : slope (m/M) = -M^2/J := by
    rw [slope,div_eq_div_iff (denom_pos _).ne' hj.ne',← hJ]
    unfold denom
    field_simp
  rw [hs]
  field_simp
  linarith only [h]

private theorem tangent_end (lo : 0 ≤ l.mid) (hi : l.mid ≤ mesh)
    (h : l.endOK neg k = true) : envelope l neg (coord k) ≤ affine l (coord k) := by
  have h0 : (ordinate l.mid neg * mesh^2 + l.quad neg * scale * (k-l.mid)^2) *
      (l.mid*l.mid+(mesh-l.mid)*(mesh-l.mid)) + signed neg * scale * mesh^3 * (l.mid-k) ≤
      (l.c*mesh + l.d*k)*mesh*(l.mid*l.mid+(mesh-l.mid)*(mesh-l.mid)) := of_decide_eq_true h
  have hh := rescale (O:=(ordinate l.mid neg:ℝ)) (S:=(scale:ℝ)) (R:=(l.quad neg:ℝ))
    (k:=(k:ℝ)) (m:=(l.mid:ℝ)) (u:=(signed neg:ℝ)) (c:=(l.c:ℝ)) (d:=(l.d:ℝ))
    mesh_pos (by exact_mod_cast h0)
  exact le_trans (add_le_add_left (add_le_add_left (ordinate_sound l.mid neg lo hi) _) _) hh

private theorem envelope_chord (l : Line) (neg : Bool) (hs : s ∈ Icc a b) :
    (b-a)*envelope l neg s ≤
      (b-s)*envelope l neg a + (s-a)*envelope l neg b := by
  have hq : 0 ≤ (l.quad neg:ℝ) := by
    unfold Line.quad
    cases neg <;> simp only [ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq] <;>
      split <;> norm_num
  have hp := mul_nonneg (mul_nonneg hq sc_pos.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
      (sub_nonneg.mpr (hs.1.trans hs.2)))
  unfold envelope
  dsimp only
  linarith only [hp]

private theorem value_le (h₁ : l.lo ≤ l.mid) (h₂ : l.mid ≤ l.hi)
    (hs : s ∈ Icc (coord l.lo) (coord l.hi)) (neg : Bool) :
    value neg s ≤ envelope l neg s := by
  have lo := coord_le h₁
  have hi := coord_le h₂
  have he := abs_le.mp (angle_error s (coord l.mid))
  cases neg
  · simp only [envelope,value,Line.quad,Bool.false_eq_true,ite_false,decide_eq_true_eq,
      show (signed false:ℝ) = 1 by norm_num [signed]]
    split
    · rename_i h
      have hj := mul_le_mul_of_nonneg_right (angle_tangent lo hi hs (coord_left h)) sc_pos.le
      push_cast
      linarith only [hj]
    · have hj := mul_le_mul_of_nonneg_right he.2 sc_pos.le
      push_cast
      linarith only [hj]
  · simp only [envelope,value,Line.quad,ite_true,decide_eq_true_eq,
      show (signed true:ℝ) = -1 by norm_num [signed]]
    split
    · rename_i h
      have hj := mul_le_mul_of_nonneg_right (angle_tangent_rev lo hi hs (coord_right h)) sc_pos.le
      push_cast
      linarith only [hj]
    · have hj := mul_le_mul_of_nonneg_right he.1 sc_pos.le
      push_cast
      linarith only [hj]

theorem line_sound (hu : l.ok neg = true) (hat : l.At s) : value neg s ≤ affine l s := by
  simp only [Line.ok,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true_iff] at hu
  obtain ⟨⟨⟨lo,hl⟩,hi⟩,hh⟩ := hu
  have hs : s ∈ Icc (coord l.lo) (coord l.hi) := by
    obtain ⟨ha,hb⟩ := hat
    exact ⟨(div_le_iff₀ mesh_pos).mpr (by linarith),(le_div_iff₀ mesh_pos).mpr (by linarith)⟩
  rcases hh with h|⟨h1,h2⟩
  · exact chord_sound lo hl hi h hs
  have hm : l.lo ≤ l.mid ∧ l.mid ≤ l.hi := by unfold Line.mid; omega
  apply (value_le hm.1 hm.2 hs neg).trans
  apply between_line (envelope l neg) hs _ _ (envelope_chord l neg hs)
  · exact tangent_end (lo.trans hm.1) (hm.2.trans hi) h1
  · exact tangent_end (lo.trans hm.1) (hm.2.trans hi) h2

theorem angle_envelopes : AngleEnvelopes := by
  intro l neg x s hx hs hu hat
  have h := line_sound hu hat
  have he : arctan x = (signed neg:ℝ) * curve s := by
    rw [hs,← angle_eq hx]
    cases neg <;> norm_num [rsign,signed,arctan_neg]
  unfold Majorized
  rw [he]
  exact h

end Seven.Cert
