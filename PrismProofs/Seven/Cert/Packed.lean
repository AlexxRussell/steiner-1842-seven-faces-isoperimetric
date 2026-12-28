module

public import PrismProofs.Seven.Cert.Digits
public import PrismProofs.Seven.Cert.Eval
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Distinct triples of exponents occupy distinct positions within
the verified degree bounds. Combine like terms before using signs. -/
open Finset
namespace Seven.Cert

private theorem mixed_lt {a i j k : ℕ} (hi : i < a) (hj : j < k) :
    i + a*j < a*k := by
  have h := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

private theorem mixed_eq {a i j x y : ℕ} (hi : i < a) (hx : x < a)
    (h : i + a*j = x + a*y) : i = x ∧ j = y := by
  rcases lt_trichotomy j y with h₁|rfl|h₁
  · have := mixed_lt hi h₁
    omega
  · exact ⟨Nat.add_right_cancel h,rfl⟩
  · have := mixed_lt hx h₁
    omega

private theorem slot_lt {s : Grid} {x y z : ℕ} (hx : x < s.a)
    (hy : y < s.b) (hz : z < s.c) : s.slot x y z < s.size := by
  rw [Grid.size,Nat.mul_assoc]
  exact mixed_lt hx (mixed_lt hy hz)

private theorem slot_inj {s : Grid} {x y z i j k : ℕ}
    (hx : x < s.a) (hy : y < s.b) (hi : i < s.a) (hj : j < s.b)
    (h : s.slot x y z = s.slot i j k) : x = i ∧ y = j ∧ z = k := by
  obtain ⟨he,hf⟩ := mixed_eq hx hi h
  exact ⟨he,mixed_eq hy hj hf⟩

theorem polynomial_sign : PolynomialSign := by
  intro s t p v h ht hp
  obtain ⟨ι,hι,x,y,z,u,hd,hm,he,hv⟩ := h
  let : Fintype ι := hι
  simp only [P.ok,Bool.and_eq_true_iff,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hx,hy⟩,hz⟩,hm'⟩,hcode⟩ := hp
  let g := fun i => s.slot (x i) (y i) (z i)
  let F := fun n => univ.filter (fun i => g i = n)
  let f := fun n => ∑ i ∈ F n, u i
  have h1 (i : ι) := (hd i).1.trans_lt hx
  have h2 (i : ι) := (hd i).2.1.trans_lt hy
  have h3 (i : ι) := (hd i).2.2.trans_lt hz
  have inside (i : ι) (_ : i ∈ univ) : g i ∈ range s.size :=
    mem_range.mpr (slot_lt (h1 i) (h2 i) (h3 i))
  have bound (n : ℕ) (_ : n < s.size) : (f n).natAbs < 2^s.w := by
    apply lt_of_le_of_lt (Int.natAbs_sum_le (F n) u)
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro i _ _; exact Nat.zero_le _)) (hm.trans_lt hm')
  have hpack : p.code = ∑ n ∈ range s.size, f n * (s.base:ℤ)^n := by
    rw [he,← sum_fiberwise_of_maps_to (g:=g) inside]
    refine sum_congr rfl fun n _ => ?_
    unfold f
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [show s.slot (x i) (y i) (z i) = n from (mem_filter.mp hi).2]
  rw [hpack] at hcode
  have hdigit := digits_nonneg bound hcode
  rw [hv,← sum_fiberwise_of_maps_to (g:=g) inside]
  refine sum_nonneg fun n hn => ?_
  by_cases hne : (F n).Nonempty
  · obtain ⟨j,hj⟩ := hne
    have hnj := (mem_filter.mp hj).2
    have hh : (0:ℝ) ≤ (f n:ℝ) := by exact_mod_cast hdigit n (mem_range.mp hn)
    calc
      0 ≤ (f n:ℝ)*t.x^x j*t.y^y j*t.z^z j :=
        mul_nonneg (mul_nonneg (mul_nonneg hh (pow_nonneg ht.1 _))
          (pow_nonneg ht.2.1 _)) (pow_nonneg ht.2.2 _)
      _ = _ := by
        unfold f
        rw [Int.cast_sum,sum_mul,sum_mul,sum_mul]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨e₁,e₂,e₃⟩ := slot_inj (h1 i) (h2 i) (h1 j) (h2 j)
          (((mem_filter.mp hi).2 : g i = n).trans hnj.symm)
        rw [e₁,e₂,e₃]
  · have hzero : (univ.filter (fun i => g i = n)) = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [hzero,sum_empty]

end Seven.Cert
