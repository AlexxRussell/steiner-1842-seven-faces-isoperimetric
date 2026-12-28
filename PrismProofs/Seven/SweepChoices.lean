module

public import PrismProofs.Seven.Extremes
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-! Generic heights and attainment on the whole cut or a single facet. -/

open scoped InnerProductSpace Matrix Topology
open Finset Filter MeasureTheory
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {c : Space}
  {s t : Triple} {d : Bool} {v : Space}

namespace SweepChoices

/-- The direction of the intersection of two nonparallel planes. -/
def tangent (x y : Space) : Space := WithLp.toLp 2 (x.ofLp ⨯₃ y.ofLp)

theorem tangent_left (x y : Space) : ⟪x, tangent x y⟫_ℝ = 0 := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dot_self_cross x.ofLp y.ofLp

theorem tangent_right (x y : Space) : ⟪y, tangent x y⟫_ℝ = 0 := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dot_cross_self x.ofLp y.ofLp

theorem det_first (x y z : Space) : det x y z = ⟪tangent y z, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact (triple_product_eq_det x.ofLp y.ofLp z.ofLp).symm

theorem det_last (x y z : Space) : det x y z = ⟪tangent x y, z⟫_ℝ := by
  rw [← det_first, det, det, ← triple_product_eq_det, ← triple_product_eq_det,
    triple_product_permutation z.ofLp x.ofLp y.ofLp]

/-- A point on the selected face exists even when no label was selected. -/
theorem face_nonempty (P : SimpleCut p b) (hs : s.card ≤ 1) :
    {x | hit p b s x}.Nonempty := by
  obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp hs
  have he : ⟪p i, b i • p i⟫_ℝ = b i := by
    rw [real_inner_smul_right, P.unit, mul_one]
  refine ⟨b i • p i, ?_, ?_⟩
  · intro j
    by_cases h : i = j
    · subst j
      exact he.le
    · exact (P.exposed i j h).le
  · intro j hj
    rw [mem_singleton.mp (hi hj)]
    exact he

theorem face_compact (P : SimpleCut p b) (s : Triple) : IsCompact {x | hit p b s x} := by
  have closed : IsClosed {x : Space | ∀ i ∈ s, ⟪p i, x⟫_ℝ = b i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact P.bounded.inter_right closed

theorem optimum (P : SimpleCut p b) (hs : s.card ≤ 1) (c : Space) (d : Bool) :
    ∃ x, maxOn p b c s d x := by
  have hcont : Continuous (fun x : Space => ⟪c, x⟫_ℝ) := continuous_const.inner continuous_id
  cases d
  · obtain ⟨x, hx, h⟩ := (face_compact P s).exists_isMaxOn (face_nonempty P hs)
      hcont.continuousOn
    exact ⟨x, hx, fun _ hw => h hw⟩
  · obtain ⟨x, hx, h⟩ := (face_compact P s).exists_isMinOn (face_nonempty P hs)
      hcont.continuousOn
    exact ⟨x, hx, fun _ hw => h hw⟩

/-- All active constraints stay fixed, and the finitely many strict constraints
remain feasible on a common neighborhood of the zero step. -/
theorem nearby (hv : hit p b s v) {w : Space}
    (hw : ∀ i, ⟪p i, v⟫_ℝ = b i → ⟪p i, w⟫_ℝ = 0) :
    ∀ᶠ a : ℝ in 𝓝 0, hit p b s (v + a • w) := by
  have fixed (a : ℝ) (i : Label) (hi : ⟪p i, v⟫_ℝ = b i) :
      ⟪p i, v + a • w⟫_ℝ = b i := by
    rw [inner_add_right, real_inner_smul_right, hw i hi, mul_zero, add_zero, hi]
  have feas : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, ⟪p i, v + a • w⟫_ℝ ≤ b i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : ⟪p i, v⟫_ℝ = b i
    · exact Eventually.of_forall fun a => (fixed a i hi).le
    · have hc : Continuous (fun a : ℝ => ⟪p i, v + a • w⟫_ℝ) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      have ht : ⟪p i, v + (0 : ℝ) • w⟫_ℝ < b i := by
        simpa only [zero_smul, add_zero] using (hv.1 i).lt_of_ne hi
      exact ((hc.tendsto 0).eventually_lt_const ht).mono fun _ h => h.le
  exact feas.mono fun a ha => ⟨ha, fun i hi => fixed a i (hv.2 i hi)⟩

/-- Either type of extremum forces zero height change in every direction
tangent to all active constraints. -/
theorem stationary (hv : maxOn p b c s d v) (w : Space)
    (hw : ∀ i, ⟪p i, v⟫_ℝ = b i → ⟪p i, w⟫_ℝ = 0) : ⟪c, w⟫_ℝ = 0 := by
  have hn : ∀ i, ⟪p i, v⟫_ℝ = b i → ⟪p i, -w⟫_ℝ = 0 := by
    intro i hi
    rw [inner_neg_right, hw i hi, neg_zero]
  have both := (nearby hv.1 hw).and (nearby hv.1 hn)
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hp, hm⟩ := (pos.and (both.filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := hv.2 _ hp
  have h₂ := hv.2 _ hm
  suffices he : a * ⟪c, w⟫_ℝ = 0 from (mul_eq_zero.mp he).resolve_left ha.ne'
  cases d <;>
    simp only [Bool.false_eq_true, ↓reduceIte, inner_add_right, real_inner_smul_right,
      inner_neg_right, mul_neg, le_add_iff_nonneg_right, add_le_iff_nonpos_right,
      neg_nonpos, neg_nonneg] at h₁ h₂
  · exact le_antisymm h₁ h₂
  · exact le_antisymm h₂ h₁

/-- The projection of the height direction onto a plane handles both the
singleton and the empty set of active constraints. -/
theorem three_active (P : SimpleCut p b) (hc : goodDir p b c) (hv : maxOn p b c s d v)
    (A : Triple) (hA : ∀ i, i ∈ A ↔ ⟪p i, v⟫_ℝ = b i) : 3 ≤ A.card := by
  by_contra hsmall
  by_cases htwo : A.card = 2
  · obtain ⟨i, j, hij, hpair⟩ := card_eq_two.mp htwo
    have hh : hit p b {i, j} v :=
      ⟨hv.1.1, fun k hk => (hA k).mp (hpair.symm ▸ hk)⟩
    apply hc.2.2 i j hij ⟨v, hh⟩
    rw [det_last, real_inner_comm]
    apply stationary hv
    intro k hk
    have hmem := (hA k).mpr hk
    rw [hpair, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact tangent_left _ _
    · exact tangent_right _ _
  · have hone : A.card ≤ 1 := by omega
    obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp hone
    let w := c - ⟪p i, c⟫_ℝ • p i
    have hw : ⟪p i, w⟫_ℝ = 0 := by
      unfold w
      rw [inner_sub_right, real_inner_smul_right, P.unit, mul_one, sub_self]
    have hcw : ⟪c, w⟫_ℝ = 0 := by
      apply stationary hv
      intro j hj
      rw [mem_singleton.mp (hi ((hA j).mpr hj))]
      exact hw
    have hww : ⟪w, w⟫_ℝ = 0 := by
      change ⟪c - ⟪p i, c⟫_ℝ • p i, w⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, hw, hcw, mul_zero, sub_zero]
    exact hc.2.1 i ⟨⟪p i, c⟫_ℝ, sub_eq_zero.mp (inner_self_eq_zero.mp hww)⟩

end SweepChoices

/-- A minimum (`true`) or maximum (`false`) is attained at a vertex incident
to every selected plane. -/
theorem sweep_attained (P : SimpleCut p b) (hc : goodDir p b c) (hs : s.card ≤ 1) (d : Bool) :
    ∃ t ∈ cells p b, ∃ v, hit p b t v ∧ s ⊆ t ∧ maxOn p b c s d v := by
  classical
  obtain ⟨x, hx⟩ := SweepChoices.optimum P hs c d
  let A := univ.filter (fun i => ⟪p i, x⟫_ℝ = b i)
  have hA : ∀ i, i ∈ A ↔ ⟪p i, x⟫_ℝ = b i := by simp [A]
  obtain ⟨t, ht, hcard⟩ := le_card_iff_exists_subset_card.mp
    (SweepChoices.three_active P hc hx A hA)
  have hh : hit p b t x := ⟨hx.1.1, fun i hi => (hA i).mp (ht hi)⟩
  exact ⟨t, mem_cells.mpr ⟨hcard, x, hh⟩, x, hh,
    fun i hi => P.exactThree t x hcard hh i (hx.1.2 i hi), hx⟩

namespace SweepChoices

/-- The shared point turns a vanishing cross product into an equality
between the scaled normals, contradicting strict exposure. -/
theorem pair_nonzero (P : SimpleCut p b) {i j : Label} (hij : i ≠ j)
    (hv : hit p b {i, j} v) : tangent (p i) (p j) ≠ 0 := by
  intro hz
  have hz' : (p i).ofLp ⨯₃ (p j).ofLp = 0 :=
    congrArg (fun z : Space => z.ofLp) hz
  have dot (u : Space) : u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have he := cross_cross_eq_smul_sub_smul (p i).ofLp (p j).ofLp v.ofLp
  rw [hz', map_zero, LinearMap.zero_apply, dot, dot, hv.2 i (by simp), hv.2 j (by simp)] at he
  have hs : b i • p j = b j • p i := WithLp.ofLp_injective 2 (sub_eq_zero.mp he.symm)
  have h := congrArg (fun z : Space => ⟪z, p i⟫_ℝ) hs
  change ⟪b i • p j, p i⟫_ℝ = ⟪b j • p i, p i⟫_ℝ at h
  rw [real_inner_smul_left, real_inner_smul_left, P.unit, mul_one] at h
  apply (P.exposed i j hij).ne
  rw [real_inner_smul_right]
  exact h

theorem outside (S : Submodule ℝ Space) (hS : S ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure Space), x ∉ S := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume S hS

theorem avoid_lines (P : SimpleCut p b) :
    ∀ᵐ x ∂(volume : Measure Space), ∀ i, ¬ ∃ r : ℝ, x = r • p i := by
  refine ae_all_iff.mpr fun i => ?_
  have hn : p i ≠ 0 := by
    intro hi
    have h := P.unit i
    rw [hi, inner_zero_left] at h
    exact zero_ne_one h
  have hproper : Submodule.span ℝ {p i} ≠ ⊤ := by
    intro htop
    have h := finrank_span_singleton (K := ℝ) hn
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h
    exact (by decide : (3 : ℕ) ≠ 1) h
  refine (outside _ hproper).mono ?_
  rintro x hx ⟨r, hr⟩
  exact hx (Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩)

theorem avoid_planes (p : Label → Space) :
    ∀ᵐ x ∂(volume : Measure Space), ∀ i j, tangent (p i) (p j) ≠ 0 →
      det (p i) (p j) x ≠ 0 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hn => ?_
  let w := tangent (p i) (p j)
  have hproper : LinearMap.ker (innerₗ Space w) ≠ ⊤ := by
    intro ht
    have hw : w ∈ LinearMap.ker (innerₗ Space w) := ht.symm ▸ Submodule.mem_top
    exact hn (inner_self_eq_zero.mp (LinearMap.mem_ker.mp hw))
  refine (outside _ hproper).mono fun x hx he => hx ?_
  rw [LinearMap.mem_ker, innerₗ_apply_apply]
  exact (det_last _ _ _).symm.trans he

end SweepChoices

/-- Almost every height direction avoids all normal lines and all planes
spanned by pairs with nonzero cross product. -/
theorem choose_dir (P : SimpleCut p b) : ∃ c, goodDir p b c := by
  obtain ⟨x, hl, hp⟩ := ((SweepChoices.avoid_lines P).and (SweepChoices.avoid_planes p)).exists
  refine ⟨x, ?_, hl, ?_⟩
  · intro i j k hcell
    apply hp j k
    intro hz
    apply P.regular i j k hcell
    rw [SweepChoices.det_first, hz, inner_zero_left]
  · rintro i j hij ⟨v, hv⟩
    exact hp i j (SweepChoices.pair_nonzero P hij hv)

end Seven
