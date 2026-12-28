module

public import PrismProofs.Seven.Slices
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-! Slicing equality in the equal-volume case. The slices below
matched thresholds have exactly equal volume in the two summands. -/

open Set MeasureTheory
open scoped Pointwise InnerProductSpace
noncomputable section
namespace Seven.Slices

variable {A B : Set Space} {u : Space} {s t x : ℝ}

theorem body_convex (p : Label → Space) (b : Label → ℝ) : Convex ℝ (body p b) := by
  intro v hv w hw a c ha hc he i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ a * b i + c * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hv i) ha) (mul_le_mul_of_nonneg_left (hw i) hc)
    _ = b i := by rw [← add_mul,he,one_mul]

theorem rising (hA : IsCompact A) (hc : Convex ℝ A)
    (hs : mass u A s ∈ Ioo 0 (erosionRoot A)) (ht : s < t) :
    mass u A s < mass u A t := by
  have hn := ne_of_pos hs.1
  have hh := hn.mono (show below u A s ⊆ A from inter_subset_left)
  have hcont : Continuous (fun y : Space => ⟪u,y⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨z,_,hz⟩ := hA.exists_isMaxOn hh hcont.continuousOn
  let w := max t ⟪u,z⟫_ℝ
  have hw : t ≤ w := le_max_left _ _
  have hws : 0 < w-s := sub_pos.mpr (ht.trans_le hw)
  let r := (t-s)/(w-s)
  have hr : 0 < r := div_pos (sub_pos.mpr ht) hws
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hws).mpr (by linarith))
  have eq : (1-r)*s + r*w = t := by
    unfold r
    field_simp
    ring
  have hsub : (1-r) • below u A s + r • A ⊆ below u A t := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,_,⟨y',hy',rfl⟩,rfl⟩
    refine ⟨hc hy.1 hy' hr' hr.le (by ring),?_⟩
    have hw' : ⟪u,y'⟫_ℝ ≤ w := (hz hy').trans (le_max_right _ _)
    rw [mem_ofPred_eq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy.2 hr')
      (mul_le_mul_of_nonneg_left hw' hr.le)).trans_eq eq
  have h := (root_add hn.smul_set ((compact hA u s).smul (1-r))
    hh.smul_set (hA.smul r)).trans (erosionRoot_mono hsub (compact hA u t))
  rw [erosionRoot_smul _ hr',erosionRoot_smul _ hr.le] at h
  unfold mass at hs ⊢
  linarith only [h,mul_pos hr (sub_pos.mpr hs.2)]

theorem complement (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (t : ℝ) :
    mass (-u) A (-t)^3 = vol3 A - mass u A t ^ 3 := by
  rw [mass,mass,erosionRoot_cube,erosionRoot_cube]
  linarith only [split hu hA t]

theorem matched (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (he : EqualSum A B) (hx : x ∈ Ioo 0 (erosionRoot A))
    (hs : mass u A s = x) (ht : mass u B t = x) :
    mass u (A+B) (s+t) = 2*x := by
  have hp : 0 < mass u A s := hs.symm ▸ hx.1
  have hq : 0 < mass u B t := ht.symm ▸ hx.1
  have hlo := part_sum hA hB hp hq
  rw [hs,ht] at hlo
  have ha := complement hu hA s
  have hb := complement hu hB t
  rw [hs] at ha
  rw [ht,← he.1] at hb
  have heq := cube_strict.injective (show mass (-u) A (-s)^3 =
    mass (-u) B (-t)^3 from ha.trans hb.symm)
  have hp' : 0 < mass (-u) A (-s) := by
    apply cube_strict.lt_iff_lt.mp
    rw [ha,← erosionRoot_cube A,zero_pow (by decide : 3 ≠ 0)]
    exact sub_pos.mpr (cube_strict hx.2)
  have hq' : 0 < mass (-u) B (-t) := heq ▸ hp'
  have hhi := part_sum hA hB hp' hq'
  rw [← heq,← neg_add] at hhi
  have hh := cube_strict.monotone hhi
  change (_ + _) ^ 3 ≤ mass (-u) (A+B) (-(s+t)) ^ 3 at hh
  have hh' : (2*mass (-u) A (-s))^3 ≤ vol3 (A+B) - mass u (A+B) (s+t)^3 := by
    rw [two_mul,← complement hu (hA.add hB) (s+t)]
    exact hh
  rw [mul_pow,ha,← erosionRoot_cube (A+B),he.2,mul_pow,erosionRoot_cube] at hh'
  apply le_antisymm _ (by linarith only [hlo])
  apply cube_strict.le_iff_le.mp
  linarith only [hh']

def quantile (u : Space) (A : Set Space) := Function.invFun (mass u A)

theorem level (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hx : x ∈ Ioo 0 (erosionRoot A)) :
    mass u A (quantile u A x) = x := Function.invFun_eq (exists_mass hu hA hx)

theorem quantile_le (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hc : Convex ℝ A)
    (hx : x ∈ Ioo 0 (erosionRoot A)) (hs : x ≤ mass u A s) :
    quantile u A x ≤ s := by
  have h := level hu hA hx
  by_contra! hn
  have hh : mass u A s ∈ Ioo 0 (erosionRoot A) :=
    ⟨hx.1.trans_le hs,((mono hA u hn.le).trans_eq h).trans_lt hx.2⟩
  exact (rising hA hc hh hn).not_ge (h.le.trans hs)

theorem roots_eq (he : EqualSum A B) : erosionRoot B = erosionRoot A := by
  apply cube_strict.injective
  change erosionRoot B ^ 3 = erosionRoot A ^ 3
  rw [erosionRoot_cube,erosionRoot_cube,he.1]

theorem midpoint (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B) (he : EqualSum A B)
    {a b c : ℝ} (h₁ : a ∈ Ioo 0 (erosionRoot A)) (h₂ : b ∈ Ioo 0 (erosionRoot A))
    (h₃ : c ∈ Ioo 0 (erosionRoot A)) (h : a+c = 2*b) :
    quantile u A b + quantile u B b ≤ quantile u A a + quantile u B c := by
  have hL := level hu hA h₁
  have hR := level hu hB (show c ∈ Ioo 0 (erosionRoot B) by rwa [roots_eq he])
  have hm := matched hu hA hB he h₂ (level hu hA h₂)
    (level hu hB (by rwa [roots_eq he]))
  have hsum := part_sum hA hB (show 0 < mass u A (quantile u A a) by rw [hL]; exact h₁.1)
    (show 0 < mass u B (quantile u B c) by rw [hR]; exact h₃.1)
  rw [hL,hR,h] at hsum
  by_contra! hn
  have hh : mass u (A+B) (quantile u A a + quantile u B c) ∈ Ioo 0 (erosionRoot (A+B)) := by
    have hn' := (mono (hA.add hB) u hn.le).trans_eq hm
    rw [he.2]
    constructor <;> linarith only [hn',hsum,h₂.1,h₂.2]
  exact (rising (hA.add hB) (ha.add hb) hh hn).not_ge (hm.le.trans hsum)

end Seven.Slices
