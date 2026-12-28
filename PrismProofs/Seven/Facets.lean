module

public import PrismProofs.Seven.Surface
public import PrismProofs.Seven.Optimal

@[expose] public section

/-! A supporting plane counts as a facet only when the portion of it
lying in the body has positive planar Lebesgue measure. -/
open MeasureTheory Set Real
open scoped InnerProductSpace
noncomputable section
namespace Seven
open Faces

def SevenFacets (K : Set Space) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧
  ∃ (p : Label → Space) (b : Label → ℝ),
    (∀ i, ‖p i‖ = 1) ∧ Function.Injective p ∧ K = body p b ∧
    ∀ i, 0 < volume (face p b i)

theorem SevenFacets.planes {K : Set Space} (h : SevenFacets K) : SevenPlanes K := by
  obtain ⟨hc,hn,p,b,hu,hi,hk,_⟩ := h
  exact ⟨hc,hn,p,b,hu,hi,hk⟩

theorem IsOptimalPrism.facets {K : Set Space} (h : IsOptimalPrism K) : SevenFacets K := by
  have hK := h.planes
  obtain ⟨p,c,r,hp,hr,rfl⟩ := (prism_iff K).mp h
  let b := fun i => r + ⟪p i,c⟫_ℝ
  refine ⟨hK.1,hK.2.1,p,b,hp.unit,hp.injective,shift_body p (fun _ => r) c,?_⟩
  intro i
  let y : Plane (p i) := ⟨c - ⟪p i,c⟫_ℝ • p i, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hp.unit]
    ring⟩
  have hy : y ∈ trimmed p b i 0 := by
    intro j hj
    have he : b i • p i + (y : Space) = r • p i + c := by
      change (r + ⟪p i,c⟫_ℝ) • p i + (c - ⟪p i,c⟫_ℝ • p i) = _
      rw [add_smul]; abel
    rw [he,inner_add_right,real_inner_smul_right]
    have hj' := mul_lt_of_lt_one_right hr (distinct_dot hp.unit hp.injective hj)
    simpa [b] using add_lt_add_left hj' ⟪p j,c⟫_ℝ
  apply lt_of_lt_of_le _ (measure_mono (trimmed_subset hp.unit (le_refl 0) i))
  exact Measure.measure_pos_of_mem_nhds volume ((trimmed_open p b i 0).mem_nhds hy)

theorem planar_bound (H : LocalBounds) (p : Label → Space) (b : Label → ℝ)
    (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hp : IsCompact (body p b)) (hn : (interior (body p b)).Nonempty) :
    270*tan (π/5)*vol3 (body p b)^2 ≤ facetArea p b ^ 3 ∧
    (facetArea p b ^ 3 = 270*tan (π/5)*vol3 (body p b)^2 ↔ IsOptimalPrism (body p b)) := by
  rw [← surface_eq_facetArea hu hi hp hn]
  exact (geometric_solution H (K:=body p b) ⟨hp,hn,p,b,hu,hi,rfl⟩).2.2

theorem optimal_facets (H : LocalBounds) {F : ℝ} (hF : 0 < F) :
    ∃ P : Set Space, SevenFacets P ∧ IsOptimalPrism P ∧ surface P = F ∧
      ∀ K : Set Space, SevenFacets K → surface K = F →
      vol3 K ≤ vol3 P ∧ (vol3 K = vol3 P ↔ IsOptimalPrism K) := by
  obtain ⟨P,_,hp,h,hm⟩ := at_area H hF
  exact ⟨P,hp.facets,hp,h,fun K hK => hm K hK.planes⟩

end Seven
