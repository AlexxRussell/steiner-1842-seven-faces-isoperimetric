module

public import PrismProofs.Seven.Cert.Core
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Seven.Cert

open Finset

private def digitSum (k n : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, d i * (2^k)^i

private theorem digitSum_succ (k n : ℕ) (d : ℕ → ℕ) :
    digitSum k (n+1) d = d 0 + digitSum k n (fun i => d (i+1)) * 2^k := by
  unfold digitSum
  rw [sum_range_succ', pow_zero, mul_one, add_comm, sum_mul]
  simp only [pow_succ, mul_assoc]

-- Reduction modulo the base compares the low digits. Division by the base
-- gives the same mask equality on the remaining digits.
private theorem digitSum_mask_le {k n : ℕ} {d m : ℕ → ℕ}
    (hd : ∀ i < n, d i < 2^k) (hm : ∀ i < n, m i < 2^k)
    (h : (digitSum k n d &&& digitSum k n m) = digitSum k n m) :
    ∀ i < n, m i ≤ d i := by
  induction n generalizing d m with
  | zero => simp
  | succ n ih =>
    have hd0 := hd 0 (Nat.zero_lt_succ n)
    have hm0 := hm 0 (Nat.zero_lt_succ n)
    rw [digitSum_succ, digitSum_succ] at h
    intro i hi
    cases i with
    | zero =>
      have low := congrArg (fun x : ℕ => x % 2^k) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd0,
        Nat.mod_eq_of_lt hm0] at low
      exact le_trans (le_of_eq low.symm) Nat.and_le_left
    | succ i =>
      have tail := congrArg (fun x : ℕ => x / 2^k) h
      simp only [Nat.and_div_two_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hd0, Nat.div_eq_of_lt hm0, zero_add] at tail
      exact ih (d := fun j => d (j+1)) (m := fun j => m (j+1))
        (fun j hj => hd (j+1) (Nat.succ_lt_succ hj))
        (fun j hj => hm (j+1) (Nat.succ_lt_succ hj)) tail i (Nat.lt_of_succ_lt_succ hi)

private theorem marks_digitSum (w n : ℕ) :
    marks w n = digitSum (w+1) n (fun _ => 2^w) := by
  have hb := Nat.one_lt_two_pow' w
  have hg := geom_sum_mul_add (2^(w+1) - 1 : ℕ) n
  rw [Nat.sub_add_cancel hb.le] at hg
  unfold marks digitSum
  rw [Nat.pow_mul, ← hg, Nat.add_sub_cancel, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hb),
    mul_comm _ (2^w), mul_sum]

-- The lower bound on each signed coefficient makes the conversion to ℕ exact.
private theorem shifted_digitSum {w n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, (f i).natAbs < 2^w) :
    (∑ i ∈ range n, f i * (↑(2^(w+1) : ℕ) : ℤ)^i) + ↑(marks w n) =
      ↑(digitSum (w+1) n (fun i => (f i + ↑(2^w : ℕ)).toNat)) := by
  rw [marks_digitSum]
  unfold digitSum
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h : 0 ≤ f i + ↑(2^w : ℕ) := by
    have := hf i (mem_range.mp hi)
    omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (2^(w+1) : ℕ), Int.toNat_of_nonneg h, add_mul]

/-- Every marked digit of the shifted evaluation is at least its offset. -/
theorem digits_nonneg {w n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, (f i).natAbs < 2^w)
    (hp : bitsOK w n (∑ i ∈ range n, f i * (↑(2^(w+1) : ℕ) : ℤ)^i) = true) :
    ∀ i < n, 0 ≤ f i := by
  simp only [bitsOK, beq_iff_eq] at hp
  rw [shifted_digitSum hf, Int.toNat_natCast, marks_digitSum] at hp
  have hd : ∀ i < n, (f i + ↑(2^w : ℕ)).toNat < 2^(w+1) := by
    intro i hi
    have := hf i hi
    rw [Nat.two_pow_succ]
    omega
  have hm : 2^w < 2^(w+1) := Nat.pow_lt_pow_succ (by decide)
  intro i hi
  have h := digitSum_mask_le hd (fun _ _ => hm) hp i hi
  have := hf i hi
  omega

end Seven.Cert
