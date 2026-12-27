import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Seven

/-- Number of triangles containing a vertex. -/
def occ (f : Fin 10 → Finset (Fin 7)) (i : Fin 7) : ℕ :=
  (univ.filter fun j => i ∈ f j).card

namespace TenTriangles

variable {f : Fin 10 → Finset (Fin 7)}

private def star (f : Fin 10 → Finset (Fin 7)) (i : Fin 7) : Finset (Fin 10) :=
  univ.filter fun j => i ∈ f j

private theorem card_star (i : Fin 7) : (star f i).card = occ f i := rfl

private theorem mem_star {j : Fin 10} {i : Fin 7} : j ∈ star f i ↔ i ∈ f j := by
  simp [star]

private def Paired (f : Fin 10 → Finset (Fin 7)) : Prop :=
  ∀ i k : Fin 7, i ≠ k →
    (star f i ∩ star f k).card = 0 ∨ (star f i ∩ star f k).card = 2

/-- Count incidences with an arbitrary set of triangle indices in two orders. -/
private theorem incidences (size : ∀ j, (f j).card = 3) (s : Finset (Fin 10)) :
    (∑ i, (s ∩ star f i).card) = s.card * 3 := by
  simp only [star, inter_filter, inter_univ, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro j _
  rw [← card_filter, filter_mem_eq_inter, univ_inter, size]

/-- A vertex belongs to at most six triangles. Below six it misses another vertex. -/
private theorem degree (size : ∀ j, (f j).card = 3) (pairs : Paired f) (i : Fin 7) :
    occ f i ≤ 6 ∧ (occ f i < 6 → ∃ k, Disjoint (star f i) (star f k)) := by
  let s := univ.erase i
  have cs : s.card = 6 := by simp [s]
  have flags : (∑ k ∈ s, (star f i ∩ star f k).card) = occ f i * 2 := by
    have h := incidences size (star f i)
    rw [← add_sum_erase _ _ (mem_univ i), inter_self, card_star] at h
    unfold s
    omega
  have limits : ∀ k ∈ s, (star f i ∩ star f k).card ≤ 2 := by
    intro k hk
    have h := pairs i k (mem_erase.mp hk).1.symm
    omega
  constructor
  · have h := sum_le_sum limits
    rw [flags, sum_const, Nat.nsmul_eq_mul, cs] at h
    omega
  · intro hi
    have hlt : (∑ k ∈ s, (star f i ∩ star f k).card) < ∑ _k ∈ s, 2 := by
      rw [flags, sum_const, Nat.nsmul_eq_mul, cs]
      omega
    obtain ⟨k, hk, hklt⟩ := exists_lt_of_sum_lt hlt
    refine ⟨k, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp ?_)⟩
    have h := pairs i k (mem_erase.mp hk).1.symm
    omega

/-- If all triples have weight at most 14, find a pair of weight 10 with
all five other weights equal to 4. Put the smaller weight first. -/
private theorem weights (d : Fin 7 → ℕ) (total : ∑ i, d i = 30)
    (bound : ∀ i, d i ≤ 6)
    (small : ¬ ∃ s : Finset (Fin 7), s.card = 3 ∧ 15 ≤ ∑ i ∈ s, d i) :
    ∃ x a, x ≠ a ∧ 4 ≤ d x ∧ d x ≤ 5 ∧ d x + d a = 10 ∧
      ∀ i, i ≠ x → i ≠ a → d i = 4 := by
  have hlarge : (∑ _i : Fin 7, 4) < ∑ i, d i := by
    rw [total, sum_const, Nat.nsmul_eq_mul, card_fin]
    decide
  obtain ⟨p, _, hp⟩ := exists_lt_of_sum_lt hlarge
  let t := univ.erase p
  have ct : t.card = 6 := by simp [t]
  have st : d p + ∑ i ∈ t, d i = 30 := (add_sum_erase univ d (mem_univ p)).trans total
  -- The six pair sums through p total 30 + 5 * d p, which exceeds 6 * 9.
  have hpair : (∑ _i ∈ t, 9) < ∑ i ∈ t, (d p + d i) := by
    rw [sum_add_distrib, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, ct]
    omega
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_sum_lt hpair
  have hne := (mem_erase.mp hq).1
  let s := t.erase q
  have cs : s.card = 5 := by
    unfold s
    rw [card_erase_of_mem hq, ct]
  have ss : d q + ∑ i ∈ s, d i = ∑ i ∈ t, d i := add_sum_erase t d hq
  have le14 : ∀ i ∈ s, d p + d q + d i ≤ 14 := by
    intro i hi
    obtain ⟨hiq, hit⟩ := mem_erase.mp hi
    have hip := (mem_erase.mp hit).1
    by_contra h
    apply small
    refine ⟨{i, q, p}, ?_, ?_⟩
    · simp [hiq, hip, hne]
    · rw [sum_insert (by simp [hiq, hip]), sum_insert (by simp [hne]), sum_singleton]
      omega
  -- Summing all five triples counts each of p and q four extra times.
  have s14 : (∑ i ∈ s, (d p + d q + d i)) = 4 * (d p + d q) + 30 := by
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, cs]
    omega
  have c14 : (∑ _i ∈ s, 14) = 70 := by
    rw [sum_const, Nat.nsmul_eq_mul, cs]
  have eq10 : d p + d q = 10 := by
    have h := sum_le_sum le14
    rw [s14, c14] at h
    omega
  have eq14 := (sum_eq_sum_iff_of_le le14).mp (by rw [s14, c14, eq10])
  have hp6 := bound p
  refine ⟨q, p, hne, by omega, by omega, by omega, ?_⟩
  intro i hiq hip
  have hi := eq14 i (mem_erase.mpr ⟨hiq, mem_erase.mpr ⟨hip, mem_univ _⟩⟩)
  omega

/-- Removing two disjoint stars preserves even incidence at each vertex
of even degree. In particular it cannot leave a single occurrence there. -/
private theorem no_single (pairs : Paired f) {x y z : Fin 7}
    (h : Disjoint (star f x) (star f y)) (hz : occ f z % 2 = 0) :
    (star f z ∩ (star f x ∪ star f y)ᶜ).card ≠ 1 := by
  have even : ∀ w, (star f z ∩ star f w).card % 2 = 0 := by
    intro w
    by_cases hw : z = w
    · rw [← hw, inter_self, card_star, hz]
    · rcases pairs z w hw with hw' | hw' <;> rw [hw']
  have hdis : Disjoint (star f z ∩ star f x) (star f z ∩ star f y) :=
    h.mono inter_subset_right inter_subset_right
  have count := card_sdiff_add_card_inter (star f z) (star f x ∪ star f y)
  rw [sdiff_eq_inter_compl, inter_union_distrib_left, card_union_of_disjoint hdis,
    card_star] at count
  have hx := even x
  have hy := even y
  omega

/-- A missed vertex must be the other member of the distinguished pair.
Otherwise there would be two identical triangles, or one triangle whose
vertices all lie in a two-element set. -/
private theorem partner (nodup : Function.Injective f) (size : ∀ j, (f j).card = 3)
    (pairs : Paired f) {x a y : Fin 7} (hxa : x ≠ a)
    (lo : 4 ≤ occ f x) (hi : occ f x ≤ 5) (sum : occ f x + occ f a = 10)
    (low : ∀ i, i ≠ x → i ≠ a → occ f i = 4)
    (hxy : x ≠ y) (h : Disjoint (star f x) (star f y)) : y = a := by
  by_contra hya
  have hy := low y hxy.symm hya
  let r := (star f x ∪ star f y)ᶜ
  have cr : r.card + occ f x = 6 := by
    unfold r
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint h, card_star, card_star, hy]
    omega
  by_cases h4 : occ f x = 4
  · obtain ⟨j, k, hjk, hr⟩ := card_eq_two.mp (show r.card = 2 by omega)
    apply hjk
    apply nodup
    ext z
    have hz : occ f z % 2 = 0 := by
      by_cases hzx : z = x
      · rw [hzx, h4]
      by_cases hza : z = a
      · rw [hza]
        omega
      rw [low z hzx hza]
    have hn : (star f z ∩ r).card ≠ 1 := no_single pairs h hz
    rw [hr] at hn
    constructor
    · intro hj
      by_contra hk
      apply hn
      rw [inter_insert_of_mem (mem_star.mpr hj), inter_singleton_of_notMem (mt mem_star.mp hk),
        insert_empty_eq, card_singleton]
    · intro hk
      by_contra hj
      apply hn
      rw [inter_insert_of_notMem (mt mem_star.mp hj), inter_singleton_of_mem (mem_star.mpr hk),
        card_singleton]
  · obtain ⟨j, hr⟩ := card_eq_one.mp (show r.card = 1 by omega)
    have sub : f j ⊆ {x, a} := by
      intro z hz
      by_contra nz
      simp only [mem_insert, mem_singleton, not_or] at nz
      have even : occ f z % 2 = 0 := by rw [low z nz.1 nz.2]
      have hn : (star f z ∩ r).card ≠ 1 := no_single pairs h even
      exact hn (by rw [hr, inter_singleton_of_mem (mem_star.mpr hz), card_singleton])
    have hs := card_le_card sub
    rw [size j, card_pair hxa] at hs
    omega

private theorem transversal {x a : Fin 7} (sum : occ f x + occ f a = 10)
    (h : Disjoint (star f x) (star f a)) (j : Fin 10) : (f j ∩ {x, a}).card = 1 := by
  have cover : star f x ∪ star f a = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint h, card_star, card_star, sum, Fintype.card_fin]
  have hj : j ∈ star f x ∪ star f a := by rw [cover]; exact mem_univ _
  rcases mem_union.mp hj with hx | ha
  · have ha : a ∉ f j := fun hja => disjoint_left.mp h hx (mem_star.mpr hja)
    rw [inter_insert_of_mem (mem_star.mp hx), inter_singleton_of_notMem ha,
      insert_empty_eq, card_singleton]
  · have hx : x ∉ f j := fun hjx => disjoint_left.mp h (mem_star.mpr hjx) ha
    rw [inter_insert_of_notMem hx, inter_singleton_of_mem (mem_star.mp ha), card_singleton]

end TenTriangles

open TenTriangles in
theorem ten_triangles (f : Fin 10 → Finset (Fin 7)) (nodup : Function.Injective f)
    (size : ∀ j, (f j).card = 3) (allused : ∀ i, 3 ≤ Seven.occ f i)
    (paired : ∀ i k : Fin 7, i ≠ k →
      (univ.filter fun j => i ∈ f j ∧ k ∈ f j).card ∈ ({0, 2} : Finset ℕ)) :
    (∃ s : Finset (Fin 7), s.card = 3 ∧ 15 ≤ ∑ i ∈ s, Seven.occ f i) ∨
    (∃ s : Finset (Fin 7), s.card = 2 ∧ ∀ j, (f j ∩ s).card = 1) := by
  apply or_iff_not_imp_left.mpr
  intro small
  have pairs : Paired f := by
    intro i k hik
    unfold TenTriangles.star
    simpa only [filter_and, mem_insert, mem_singleton] using paired i k hik
  have total : ∑ i, occ f i = 30 := by
    simpa only [univ_inter, card_star, card_fin] using incidences size univ
  obtain ⟨x, a, hxa, lo, hi, sum, low⟩ :=
    weights (occ f) total (fun i => (degree size pairs i).1) small
  obtain ⟨y, h⟩ := (degree size pairs x).2 (by omega)
  have hxy : x ≠ y := by
    intro he
    have hc := disjoint_iff_inter_eq_empty.mp h
    rw [← he, inter_self] at hc
    have hx := allused x
    rw [← card_star, hc, card_empty] at hx
    omega
  have hya := partner nodup size pairs hxa lo hi sum low hxy h
  rw [hya] at h
  exact ⟨{x, a}, card_pair hxa, transversal sum h⟩

end Seven
#print axioms Seven.occ
#print axioms Seven.ten_triangles
