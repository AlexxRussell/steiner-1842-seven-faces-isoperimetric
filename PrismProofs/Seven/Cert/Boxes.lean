module

public import PrismProofs.Seven.Cert.Check
public import PrismProofs.Seven.Cert.Meaning
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exact coverage by the two charts. Finite nonnegative parameters
give the right convention at open dyadic endpoints. -/

noncomputable section
namespace Seven.Cert

def Part.Holds (p : Part) (rev : Bool) (u : ℝ) : Prop :=
  0 < (p.den:ℝ) ∧
    if rev then (p.l:ℝ) ≤ u*p.den ∧ u*p.den < (p.h:ℝ)
    else (p.l:ℝ) < u*p.den ∧ u*p.den ≤ (p.h:ℝ)

theorem Part.Holds.cut {p : Part} {rev : Bool} {u : ℝ} (h : p.Holds rev u) :
    p.left.Holds rev u ∨ p.right.Holds rev u := by
  rcases h with ⟨hd,h⟩
  cases rev
  · simp only [Bool.false_eq_true, ite_false] at h
    by_cases h' : 2 * (u*p.den) ≤ (p.l:ℝ) + p.h
    · left
      simp only [Part.Holds, Part.left, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Bool.false_eq_true, ite_false]
      exact ⟨by linarith,by linarith [h.1],by linarith⟩
    · right
      simp only [Part.Holds, Part.right, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Bool.false_eq_true, ite_false]
      exact ⟨by linarith,by linarith,by linarith [h.2]⟩
  · simp only [ite_true] at h
    by_cases h' : 2 * (u*p.den) < (p.l:ℝ) + p.h
    · left
      simp only [Part.Holds, Part.left, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ite_true]
      exact ⟨by linarith,by linarith [h.1],by linarith⟩
    · right
      simp only [Part.Holds, Part.right, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ite_true]
      exact ⟨by linarith,by linarith,by linarith [h.2]⟩

theorem Part.Holds.param {p : Part} {rev : Bool} {u : ℝ} (h : p.Holds rev u) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < p.divisor ik t ∧ p.num ik t rev / p.divisor ik t = u := by
  rcases h with ⟨hd,h⟩
  cases rev
  · simp only [Bool.false_eq_true, ite_false] at h
    let t := ((p.h:ℝ)-u*p.den)/(u*p.den-(p.l:ℝ))
    have ha := sub_pos.mpr h.1
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h.2) ha.le
    have he : 0 < p.divisor ik t := by
      simp only [Part.divisor, ik, Int.cast_one]
      positivity
    refine ⟨t,ht,he,(div_eq_iff he.ne').mpr ?_⟩
    simp only [Part.num, Part.divisor, ik, Bool.false_eq_true, ite_false, Int.cast_one]
    have hg : t*(u*p.den-(p.l:ℝ)) = (p.h:ℝ)-u*p.den :=
      div_mul_cancel₀ _ ha.ne'
    linarith
  · simp only [ite_true] at h
    let t := (u*p.den-(p.l:ℝ))/((p.h:ℝ)-u*p.den)
    have ha := sub_pos.mpr h.2
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h.1) ha.le
    have he : 0 < p.divisor ik t := by
      simp only [Part.divisor, ik, Int.cast_one]
      positivity
    refine ⟨t,ht,he,(div_eq_iff he.ne').mpr ?_⟩
    simp only [Part.num, Part.divisor, ik, ite_true, Int.cast_one]
    have hg : t*((p.h:ℝ)-u*p.den) = u*p.den-(p.l:ℝ) :=
      div_mul_cancel₀ _ ha.ne'
    linarith

theorem Part.in_order {p q : Part} {x y : ℝ} (a : p.Holds false x) (b : q.Holds false y)
    (h : x ≤ y) : ¬ q.h*p.den ≤ p.l*q.den := by
  simp only [Part.Holds, Bool.false_eq_true, ite_false] at a b
  intro hn
  have hv : (q.h:ℝ)*p.den ≤ (p.l:ℝ)*q.den := by exact_mod_cast hn
  have hx := mul_lt_mul_of_pos_right a.2.1 b.1
  have hy := mul_le_mul_of_nonneg_right b.2.2 a.1.le
  have hxy := mul_le_mul_of_nonneg_right h (mul_pos a.1 b.1).le
  linarith

theorem Ordered.ypos {H x y z : ℝ} (o : Ordered H x y z) : 0 < y :=
  by linarith [o.sum,o.zy]
theorem Ordered.xpos {H x y z : ℝ} (o : Ordered H x y z) : 0 < x :=
  o.ypos.trans_le o.yx

structure AtBox (B : Box) (neg : Bool) (H x y z : ℝ) : Prop where
  ord : Ordered H x y z
  side : if neg then z < 0 else 0 ≤ z
  first : B.x.Holds neg (if neg then H/(H+1+y) else 1/(1+x))
  second : B.y.Holds false (if neg then 1/(1-z) else 1/(1+y))
  third : B.z.Holds false (if neg then (1-z)/(1+y) else 1/(1+z))

variable {H x y z : ℝ} {B : Box} {neg : Bool}

theorem pos_full (o : Ordered H x y z) (hz : 0 ≤ z) :
    AtBox full false H x y z := by
  have aux : ∀ u : ℝ, 0 ≤ u → (Part.mk 0 1 1).Holds false (1/(1+u)) := by
    intro u hu
    simp only [Part.Holds, Bool.false_eq_true, ite_false, Int.cast_zero, Int.cast_one, mul_one]
    exact ⟨zero_lt_one, by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  exact ⟨o,hz,aux x o.xpos.le,aux y o.ypos.le,aux z hz⟩

theorem neg_full (o : Ordered H x y z) (hz : z < 0) :
    AtBox full true H x y z := by
  have hp := o.pos
  have hy := o.ypos
  have hu : 0 < 1-z := by linarith
  refine ⟨o,hz,?_,?_,?_⟩
  · simp only [full, Part.Holds, ite_true, Int.cast_zero, Int.cast_one, mul_one]
    exact ⟨zero_lt_one, by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · simp only [full, Part.Holds, ite_true, Bool.false_eq_true, ite_false,
      Int.cast_zero, Int.cast_one, mul_one]
    exact ⟨zero_lt_one, by positivity, (div_le_one hu).mpr (by linarith)⟩
  · simp only [full, Part.Holds, ite_true, Bool.false_eq_true, ite_false,
      Int.cast_zero, Int.cast_one, mul_one]
    exact ⟨zero_lt_one, by positivity, (div_le_one (by positivity)).mpr (by linarith [o.sum])⟩

theorem AtBox.correct (h : AtBox B false H x y z) : B.wrongOrder = false := by
  have hx := h.ord.xpos
  have hy := h.ord.ypos
  have hz : 0 ≤ z := h.side
  have h1 := Part.in_order h.first h.second
    (one_div_le_one_div_of_le (by positivity : 0 < 1+y) (add_le_add_right h.ord.yx 1))
  have h2 := Part.in_order h.second h.third
    (one_div_le_one_div_of_le (by positivity : 0 < 1+z) (add_le_add_right h.ord.zy 1))
  simp [Box.wrongOrder,h1,h2]

theorem AtBox.cut (h : AtBox B neg H x y z) (i : Axis) :
    AtBox (B.mapSide i Part.left) neg H x y z ∨
    AtBox (B.mapSide i Part.right) neg H x y z := by
  rcases h with ⟨o,s,a,b,c⟩
  cases i
  · rcases a.cut with h|h
    · exact .inl ⟨o,s,h,b,c⟩
    · exact .inr ⟨o,s,h,b,c⟩
  · rcases b.cut with h|h
    · exact .inl ⟨o,s,a,h,c⟩
    · exact .inr ⟨o,s,a,h,c⟩
  · rcases c.cut with h|h
    · exact .inl ⟨o,s,a,b,h⟩
    · exact .inr ⟨o,s,a,b,h⟩

def actual (B : Box) (neg : Bool) (t : Point) : Frame ℝ := build ik B neg t.x t.y t.z

def Charts : Prop :=
  ∀ {B : Box} {neg : Bool} {H x y z : ℝ}, AtBox B neg H x y z →
  ∃ t : Point, t.nonneg ∧ Represents (actual B neg t) neg H x y z

end Seven.Cert
