module

public import PrismProofs.Seven.Cert.Core
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Correctness of additions and products of packed real evaluations. -/
open Finset
namespace Seven.Cert

variable {s : Grid} {t : Point} {p q : P} {v w : ℝ}

theorem rep_lit (s : Grid) (t : Point) (n : ℤ) : Rep s t (lit n) (n : ℝ) := by
  refine ⟨Unit, inferInstance, (fun _ => 0), (fun _ => 0), (fun _ => 0), (fun _ => n), ?_⟩
  simp [lit, Grid.slot]

theorem rep_nat (s : Grid) (t : Point) (n : ℕ) : Rep s t (lit n) (n : ℝ) := by
  simpa using rep_lit s t n

theorem rep_X (s : Grid) (t : Point) : Rep s t (pX s) t.x := by
  refine ⟨Unit, inferInstance, (fun _ => 1), (fun _ => 0), (fun _ => 0), (fun _ => 1), ?_⟩
  simp [pX, Grid.slot]

theorem rep_Y (s : Grid) (t : Point) : Rep s t (pY s) t.y := by
  refine ⟨Unit, inferInstance, (fun _ => 0), (fun _ => 1), (fun _ => 0), (fun _ => 1), ?_⟩
  simp [pY, Grid.slot]

theorem rep_Z (s : Grid) (t : Point) : Rep s t (pZ s) t.z := by
  refine ⟨Unit, inferInstance, (fun _ => 0), (fun _ => 0), (fun _ => 1), (fun _ => 1), ?_⟩
  simp [pZ, Grid.slot]

theorem Rep.add (hp : Rep s t p v) (hq : Rep s t q w) : Rep s t (p+q) (v+w) := by
  obtain ⟨α,hα,x,y,z,a,hd,hc,he,hv⟩ := hp
  obtain ⟨β,hβ,i,j,k,b,hd',hc',he',hw⟩ := hq
  let : Fintype α := hα
  let : Fintype β := hβ
  refine ⟨α ⊕ β, inferInstance, Sum.elim x i, Sum.elim y j, Sum.elim z k, Sum.elim a b,
    ?_, ?_, ?_, ?_⟩
  · rintro (u|u)
    · exact ⟨le_max_of_le_left (hd u).1, le_max_of_le_left (hd u).2.1,
        le_max_of_le_left (hd u).2.2⟩
    · exact ⟨le_max_of_le_right (hd' u).1, le_max_of_le_right (hd' u).2.1,
        le_max_of_le_right (hd' u).2.2⟩
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add hc hc'
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) he he'
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hv hw

theorem Rep.neg (hp : Rep s t p v) : Rep s t (-p) (-v) := by
  obtain ⟨α,hα,x,y,z,a,hd,hc,he,hv⟩ := hp
  refine ⟨α,hα,x,y,z,fun i => -a i,hd,?_,?_,?_⟩
  · simp only [Int.natAbs_neg]
    exact hc
  · simp only [neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg he
  · simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hv

theorem Rep.sub (hp : Rep s t p v) (hq : Rep s t q w) : Rep s t (p-q) (v-w) := by
  rw [sub_eq_add_neg v]
  exact hp.add hq.neg

private theorem slot_add (s : Grid) (x y z i j k : ℕ) :
    s.slot (x+i) (y+j) (z+k) = s.slot x y z + s.slot i j k := by
  unfold Grid.slot
  ring

theorem Rep.mul (hp : Rep s t p v) (hq : Rep s t q w) : Rep s t (p*q) (v*w) := by
  obtain ⟨α,hα,x,y,z,a,hd,hc,he,hv⟩ := hp
  obtain ⟨β,hβ,i,j,k,b,hd',hc',he',hw⟩ := hq
  let : Fintype α := hα
  let : Fintype β := hβ
  refine ⟨α × β, inferInstance, (fun u => x u.1 + i u.2),
    (fun u => y u.1 + j u.2), (fun u => z u.1 + k u.2), (fun u => a u.1 * b u.2),
    ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨Nat.add_le_add (hd u.1).1 (hd' u.2).1,
      Nat.add_le_add (hd u.1).2.1 (hd' u.2).2.1,
      Nat.add_le_add (hd u.1).2.2 (hd' u.2).2.2⟩
  · rw [Fintype.sum_prod_type]
    simp only [Int.natAbs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact Nat.mul_le_mul hc hc'
  · change p.code * q.code = _
    rw [he, he', Finset.sum_mul, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    dsimp only
    rw [slot_add, pow_add]
    ring
  · rw [hv, hw, Finset.sum_mul, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [Int.cast_mul, pow_add]
    ring

end Seven.Cert
