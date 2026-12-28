module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Paired signed lengths for tangential polyhedra. -/

noncomputable section
open Finset

namespace Seven

def cap (h : ℝ) := 28 / (15 + 4*h)

theorem cap_anti {h k : ℝ} (h0 : 0 ≤ h) (hk : h ≤ k) : cap k ≤ cap h := by
  unfold cap
  apply div_le_div_of_nonneg_left (by norm_num)
  · linarith
  · linarith

/-- Odd signed lengths may be paired even if the perpendicular foot lies outside
the segment. The endpoints can also coincide. -/
theorem pay_pair {u v p q : ℝ}
    (hs : 0 ≤ u + v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : u < 0 → p ≤ q) (hv : v < 0 → q ≤ p) : 0 ≤ p*u + q*v := by
  by_cases hn : u < 0
  · nlinarith only [mul_nonneg hp hs,
      mul_nonneg (sub_nonneg.mpr (hu hn)) (show 0 ≤ v by linarith)]
  by_cases hm : v < 0
  · nlinarith only [mul_nonneg hq hs, mul_nonneg (sub_nonneg.mpr (hv hm)) (le_of_not_gt hn)]
  exact add_nonneg (mul_nonneg hp (le_of_not_gt hn)) (mul_nonneg hq (le_of_not_gt hm))

theorem cost_mono {d h k u v : ℝ}
    (hk : 0 ≤ k) (hh : 0 ≤ h)
    (he : h^2 = d^2 + u^2) (he' : k^2 = d^2 + v^2)
    (hs : 0 ≤ u + v) (hu : u < 0) :
    d - min d (cap h) ≤ d - min d (cap k) := by
  have hz : u^2 ≤ v^2 := by
    nlinarith only [mul_nonneg hs (show 0 ≤ v-u by linarith)]
  have hl : h ≤ k := by nlinarith
  exact sub_le_sub_left (min_le_min le_rfl (cap_anti hh hl)) _

theorem transfer_pair {d h k u v : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (he : h^2 = d^2 + u^2) (he' : k^2 = d^2 + v^2)
    (hs : 0 ≤ u + v) :
    min d (cap h)*u + min d (cap k)*v ≤ d*u + d*v := by
  have H := pay_pair hs (sub_nonneg.mpr (min_le_left d (cap h)))
    (sub_nonneg.mpr (min_le_left d (cap k))) (cost_mono hk hh he he' hs)
    (cost_mono hh hk he' he (by rwa [add_comm]))
  linarith

theorem transfer_sum {ι : Type*} [Fintype ι] (mate : ι → ι)
    (inv : Function.Involutive mate) (h d u : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (equation : ∀ i, h i ^ 2 = d i ^ 2 + u i ^ 2)
    (shared : ∀ i, d (mate i) = d i) (paired : ∀ i, 0 ≤ u i + u (mate i)) :
    ∑ i, min (d i) (cap (h i))*u i ≤ ∑ i, d i*u i := by
  let e : ι ≃ ι := ⟨mate, mate, inv, inv⟩
  have H : ∑ i, (min (d i) (cap (h i))*u i +
      min (d (e i)) (cap (h (e i)))*u (e i)) ≤
      ∑ i, (d i*u i + d (e i)*u (e i)) := by
    apply Finset.sum_le_sum
    intro i _
    have hd : d (e i) = d i := shared i
    have he := equation (e i)
    rw [hd] at he ⊢
    exact transfer_pair (hh i) (hh (e i)) (equation i) he (paired i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    e.sum_comp (fun i => min (d i) (cap (h i))*u i),
    e.sum_comp (fun i => d i*u i)] at H
  linarith

theorem transfer_trig {ι : Type*} [Fintype ι] (mate : ι → ι)
    (inv : Function.Involutive mate) (h x : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i)
    (shared : ∀ i, h (mate i) * Real.sin (x (mate i)) = h i * Real.sin (x i))
    (paired : ∀ i, 0 ≤ h i * Real.cos (x i) + h (mate i) * Real.cos (x (mate i))) :
    ∑ i, min (h i * Real.sin (x i)) (cap (h i)) * (h i * Real.cos (x i)) ≤
    ∑ i, h i * Real.sin (x i) * (h i * Real.cos (x i)) := by
  apply transfer_sum mate inv h (fun i => h i * Real.sin (x i))
    (fun i => h i * Real.cos (x i)) hh _ shared paired
  intro i
  simp only [mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]

end Seven
