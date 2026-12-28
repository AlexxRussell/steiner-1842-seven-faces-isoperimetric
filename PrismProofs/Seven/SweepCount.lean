module

public import PrismProofs.Seven.Extremes

@[expose] public section

/-! Counting singleton and global extrema of a seven-label triangle complex. -/

open Finset
noncomputable section
namespace Seven

/-- The number of directions in which this triple is extreme at the index `s`. -/
private def sweepWeight (u : Label → Bool) (s t : Triple) : ℕ :=
  (if s ⊆ t ∧ ∀ i ∈ t, i ∉ s → u i = false then 1 else 0) +
  (if s ⊆ t ∧ ∀ i ∈ t, i ∉ s → u i = true then 1 else 0)

private theorem sweep_sum_weight (T : Finset Triple) (up : Triple → Label → Bool)
    (s : Triple) :
    ∑ t ∈ T, sweepWeight (up t) s t =
      (extremes T up s false).card + (extremes T up s true).card := by
  simp only [sweepWeight, sum_add_distrib, sum_boole, Nat.cast_id, extremes]

/-- Only the three labels of `t` contribute. A unanimous triple contributes three
times, and a mixed triple contributes once, at the exceptional label. -/
private theorem sweep_triple_weight (u : Label → Bool) (t : Triple) (ht : t.card = 3) :
    ∑ i : Label, sweepWeight u {i} t = 1 + 2 * sweepWeight u ∅ t := by
  calc
    _ = ∑ i ∈ t, sweepWeight u {i} t := by
      symm
      apply sum_subset (subset_univ t)
      intro i _ hi
      simp [sweepWeight, hi]
    _ = _ := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht
      have ha : a ∉ ({b, c} : Triple) := by simp [hab, hac]
      have hb : b ∉ ({c} : Triple) := by simp [hbc]
      rw [sum_insert ha, sum_insert hb, sum_singleton]
      simp [sweepWeight, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      cases u a <;> cases u b <;> cases u c <;> simp

/-- Unique extrema in each direction globally and at each singleton
force ten triples and coverage of every label. -/
theorem sweep_count (T : Finset Triple) (up : Triple → Label → Bool)
    (h3 : ∀ t ∈ T, t.card = 3)
    (cnt : ∀ s : Triple, s.card ≤ 1 → ∀ d : Bool, (extremes T up s d).card = 1) :
    T.card = 10 ∧ ∀ i : Label, ∃ t ∈ T, i ∈ t := by
  have two (s : Triple) (hs : s.card ≤ 1) : ∑ t ∈ T, sweepWeight (up t) s t = 2 := by
    rw [sweep_sum_weight, cnt s hs false, cnt s hs true]
  constructor
  · have total : 14 = T.card + 2 * 2 := by
      calc
        14 = ∑ _i : Label, (2 : ℕ) := by simp [Label]
        _ = ∑ i : Label, ∑ t ∈ T, sweepWeight (up t) {i} t := by
          exact sum_congr rfl fun i _ => (two {i} (by simp)).symm
        _ = ∑ t ∈ T, ∑ i : Label, sweepWeight (up t) {i} t := sum_comm
        _ = ∑ t ∈ T, (1 + 2 * sweepWeight (up t) ∅ t) := by
          exact sum_congr rfl fun t ht => sweep_triple_weight (up t) t (h3 t ht)
        _ = T.card + 2 * 2 := by
          rw [sum_add_distrib, ← mul_sum, two ∅ (by simp)]
          simp
    omega
  · intro i
    obtain ⟨t, ht, _⟩ := card_eq_one_iff_existsUnique.mp (cnt {i} (by simp) false)
    unfold extremes at ht
    obtain ⟨htT, hsub, _⟩ := mem_filter.mp ht
    exact ⟨t, htT, singleton_subset_iff.mp hsub⟩

/-- A covered label lies in at least three triples when every used pair is paired. -/
theorem sweep_degree (T : Finset Triple) (h3 : ∀ t ∈ T, t.card = 3)
    (paired : ∀ i k : Label, i ≠ k →
      (T.filter fun t => i ∈ t ∧ k ∈ t).card ∈ ({0,2} : Finset ℕ))
    (h : ∀ i : Label, ∃ t ∈ T, i ∈ t) (i : Label) :
    3 ≤ (T.filter fun t => i ∈ t).card := by
  obtain ⟨t, ht, hi⟩ := h i
  have other (j : Label) (hj : j ∈ t.erase i) :
      ∃ u ∈ T, i ∈ u ∧ j ∈ u ∧ u ≠ t := by
    obtain ⟨hji, hjt⟩ := mem_erase.mp hj
    have hc := paired i j hji.symm
    simp only [mem_insert, mem_singleton] at hc
    have hm : t ∈ T.filter (fun u => i ∈ u ∧ j ∈ u) := mem_filter.mpr ⟨ht, hi, hjt⟩
    have hp := card_pos.mpr ⟨t, hm⟩
    obtain ⟨u, hu, hut⟩ := exists_mem_ne
      (s := T.filter fun u => i ∈ u ∧ j ∈ u) (by omega) t
    obtain ⟨huT, hiu, hju⟩ := mem_filter.mp hu
    exact ⟨u, huT, hiu, hju, hut⟩
  have he : (t.erase i).card = 2 := by rw [card_erase_of_mem hi, h3 t ht]
  obtain ⟨j, k, _, hjk⟩ := card_eq_two.mp he
  obtain ⟨u, hu, hiu, hju, hut⟩ := other j (by rw [hjk]; simp)
  obtain ⟨v, hv, hiv, hkv, hvt⟩ := other k (by rw [hjk]; simp)
  -- A common second triple for the two pairs would contain all of t.
  have huv : u ≠ v := by
    intro huv
    subst v
    have hsub : t ⊆ u := by
      rw [← insert_erase hi, hjk, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
      exact ⟨hiu, hju, hkv⟩
    exact hut (eq_of_subset_of_card_le hsub (by rw [h3 t ht, h3 u hu])).symm
  exact two_lt_card_iff.mpr ⟨t, u, v, mem_filter.mpr ⟨ht, hi⟩,
    mem_filter.mpr ⟨hu, hiu⟩, mem_filter.mpr ⟨hv, hiv⟩, hut.symm, hvt.symm, huv⟩

end Seven
