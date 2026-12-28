module

public import PrismProofs.Seven.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! Perturbing the levels while retaining feasibility only for original triples. -/

open scoped InnerProductSpace Topology
open Finset Filter

noncomputable section
namespace Seven
namespace Perturbation

variable {p : Label → Space}

/-- The level vectors for which the plane equations on `s` are consistent.
The other coordinates are unrestricted. -/
def consistent (p : Label → Space) (s : Triple) : Submodule ℝ (Label → ℝ) where
  carrier := {b | ∃ v : Space, ∀ i ∈ s, ⟪p i, v⟫_ℝ = b i}
  zero_mem' := ⟨0, fun _ _ => inner_zero_right _⟩
  add_mem' := by
    rintro b c ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun i hi => by rw [inner_add_right, hv i hi, hw i hi, Pi.add_apply]⟩
  smul_mem' := by
    rintro a b ⟨v, hv⟩
    exact ⟨a • v, fun i hi => by rw [real_inner_smul_right, hv i hi, Pi.smul_apply, smul_eq_mul]⟩

/-- Solving for each coordinate vector separates the coefficients of a dependence. -/
lemma independent_of_top {s : Triple} (h : consistent p s = ⊤) :
    LinearIndepOn ℝ p (s : Set Label) := by
  apply linearIndepOn_finset_iff.mpr
  intro g hg i hi
  have hb : (fun j => if j = i then (1 : ℝ) else 0) ∈ consistent p s := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨v, hv⟩ := hb
  calc
    g i = ∑ j ∈ s, g j * (if j = i then (1 : ℝ) else 0) := by simp [mul_ite, hi]
    _ = ⟪∑ j ∈ s, g j • p j, v⟫_ℝ := by
      rw [sum_inner]
      exact sum_congr rfl fun j hj => by rw [real_inner_smul_left, hv j hj]
    _ = 0 := by rw [hg, inner_zero_left]

/-- A generic choice works simultaneously for all subsets of labels. -/
lemma dense_independent (p : Label → Space) :
    Dense {b : Label → ℝ | ∀ s : Triple, b ∈ consistent p s →
      LinearIndepOn ℝ p (s : Set Label)} := by
  let D := {s : Triple // consistent p s ≠ ⊤}
  let U : D → Set (Label → ℝ) := fun s => (consistent p s.val : Set (Label → ℝ))ᶜ
  have ho (s : D) : IsOpen (U s) :=
    (consistent p s.val).isClosed_of_finiteDimensional.isOpen_compl
  have hd (s : D) : Dense (U s) := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    exact s.property ((consistent p s.val).eq_top_of_nonempty_interior'
      (Set.ne_empty_iff_nonempty.mp hn))
  apply (dense_iInter_of_isOpen ho hd).mono
  intro b hb s hs
  apply independent_of_top
  by_contra hn
  exact Set.mem_iInter.mp hb (⟨s, hn⟩ : D) hs

lemma at_most_three {s : Triple} (h : LinearIndepOn ℝ p (s : Set Label)) :
    s.card ≤ 3 := by
  have ht : LinearIndependent ℝ (fun i : s => p i) := h
  simpa only [Fintype.card_coe, Space, finrank_euclideanSpace_fin] using
    ht.fintype_card_le_finrank

/-- Index the three independent normals in exactly the order used by `det`. -/
lemma regular_of_independent {i j k : Label}
    (hc : ({i,j,k} : Triple).card = 3)
    (h : LinearIndepOn ℝ p (({i,j,k} : Triple) : Set Label)) :
    det (p i) (p j) (p k) ≠ 0 := by
  let s : Triple := {i,j,k}
  let a : Fin 3 → s := ![⟨i, by simp [s]⟩, ⟨j, by simp [s]⟩, ⟨k, by simp [s]⟩]
  have ha : Function.Surjective a := by
    rintro ⟨x, hx⟩
    simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hinj : Function.Injective a :=
    ((Fintype.bijective_iff_surjective_and_card a).mpr
      ⟨ha, by rw [Fintype.card_fin, Fintype.card_coe]; exact hc.symm⟩).1
  have ht : LinearIndependent ℝ (fun t : s => p t) := h
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![(p i).ofLp, (p j).ofLp, (p k).ofLp]
  have hrow : A.row = e.toLinearMap ∘ ((fun t : s => p t) ∘ a) := by
    funext x
    fin_cases x <;> rfl
  have hli : LinearIndependent ℝ A.row := by
    rw [hrow]
    exact (ht.comp a hinj).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero

/-- The cut inequalities are closed, also when the levels vary. -/
lemma closed_constraints {X : Type*} [TopologicalSpace X] {B : X → Label → ℝ} {V : X → Space}
    (hB : Continuous B) (hV : Continuous V) :
    IsClosed {x | V x ∈ cut p (B x)} := by
  change IsClosed {x | ∀ i, ⟪p i, V x⟫_ℝ ≤ B x i}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_const.inner hV) ((continuous_apply i).comp hB)

/-- All cuts with levels below two are contained in this fixed compact dilation. -/
def enclosure (p : Label → Space) : Set Space :=
  (fun v : Space => (2 : ℝ) • v) '' cut p unitLevels

lemma compact_enclosure (P : Normal p) : IsCompact (enclosure p) :=
  P.compact.image (by fun_prop)

lemma subset_enclosure {b : Label → ℝ} (hb : ∀ i, b i < 2) :
    cut p b ⊆ enclosure p := by
  intro v hv
  refine ⟨(2 : ℝ)⁻¹ • v, ?_, smul_inv_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0) v⟩
  intro i
  rw [real_inner_smul_right]
  exact (inv_mul_le_one₀ zero_lt_two).mpr ((hv i).trans (hb i).le)

/-- Project the closed incidence relation along the compact factor. -/
lemma closed_feasible (P : Normal p) (s : Triple) :
    IsClosed {b : Label → ℝ | ∃ v ∈ enclosure p, hit p b s v} := by
  let : CompactSpace (enclosure p) := isCompact_iff_compactSpace.mp (compact_enclosure P)
  let R := {z : (Label → ℝ) × enclosure p | hit p z.1 s z.2.val}
  have hR : IsClosed R := by
    have hv : Continuous (fun z : (Label → ℝ) × enclosure p => z.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    unfold R hit
    rw [Set.ofPred_and]
    refine (closed_constraints continuous_fst hv).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner hv) ((continuous_apply i).comp continuous_fst)
  have heq : {b : Label → ℝ | ∃ v ∈ enclosure p, hit p b s v} = Prod.fst '' R := by
    ext b
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨(b, ⟨v, hv⟩), h, rfl⟩
    · rintro ⟨⟨b, v⟩, h, rfl⟩
      exact ⟨v.val, v.property, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hR

/-- Finitely many exclusions hold on a common neighborhood of the unit levels. -/
lemma eventually_lift (P : Normal p) :
    ∀ᶠ b in 𝓝 unitLevels, (∀ i, b i < 2) → ∀ s ∈ cells p b, s ∈ cells p unitLevels := by
  have h : ∀ᶠ b in 𝓝 unitLevels, ∀ s : Triple,
      (∃ v ∈ enclosure p, hit p b s v) → ∃ v, hit p unitLevels s v := by
    apply eventually_all.mpr
    intro s
    by_cases hs : ∃ v, hit p unitLevels s v
    · exact Eventually.of_forall fun _ _ => hs
    have hn : unitLevels ∈ {b : Label → ℝ | ∃ v ∈ enclosure p, hit p b s v}ᶜ :=
      fun ⟨v, _, hv⟩ => hs ⟨v, hv⟩
    exact ((closed_feasible P s).isOpen_compl.eventually_mem hn).mono
      fun _ hb he => (hb he).elim
  filter_upwards [h] with b hb hlt s hs
  obtain ⟨hc, v, hv⟩ := mem_cells.mp hs
  exact mem_cells.mpr ⟨hc, hb s ⟨v, subset_enclosure hlt hv.1, hv⟩⟩

lemma eventually_exposed (P : Normal p) :
    ∀ᶠ b in 𝓝 unitLevels, ∀ i j, i ≠ j → ⟪p j, b i • p i⟫_ℝ < b j := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  have hc : Continuous (fun b : Label → ℝ => ⟪p j, b i • p i⟫_ℝ) :=
    continuous_const.inner ((continuous_apply i).smul continuous_const)
  have hlt : ⟪p j, unitLevels i • p i⟫_ℝ < unitLevels j := by
    simpa [unitLevels] using P.sep j i (Ne.symm hij)
  exact (hc.continuousAt.eventually_lt (continuous_apply j).continuousAt hlt).mono
    fun _ h _ => h

end Perturbation

open Perturbation in
theorem perturb {p : Label → Space} (P : Normal p) : ∃ b : Label → ℝ, SimpleCut p b := by
  have hbox : ∀ᶠ b in 𝓝 unitLevels, ∀ i, b i ∈ Set.Ioo (0 : ℝ) 2 := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply (A := fun _ : Label => ℝ) i).continuousAt.eventually_mem
      (Ioo_mem_nhds zero_lt_one one_lt_two)
  obtain ⟨b, hg, hb, he, hl⟩ := (dense_independent p).inter_nhds_nonempty
    (hbox.and ((eventually_exposed P).and (eventually_lift P)))
  have hlt (i : Label) : b i < 2 := (hb i).2
  have hclosed : IsClosed (cut p b) :=
    closed_constraints (p := p) (B := fun _ : Space => b) (V := id) continuous_const continuous_id
  refine ⟨b, P, fun i => (hb i).1, (compact_enclosure P).of_isClosed_subset hclosed
    (subset_enclosure hlt), he, ?_, ?_, hl hlt⟩
  · intro s v hc hv l hle
    by_contra hn
    have hcons : b ∈ consistent p (insert l s) := by
      refine ⟨v, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hle
      · exact hv.2 i hi
    have hcard := at_most_three (hg _ hcons)
    rw [card_insert_of_notMem hn, hc] at hcard
    exact Nat.not_succ_le_self 3 hcard
  · intro i j k hs
    obtain ⟨hc, v, hv⟩ := mem_cells.mp hs
    exact regular_of_independent hc (hg _ ⟨v, hv.2⟩)

end Seven
