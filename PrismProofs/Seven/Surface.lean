module

public import PrismProofs.Seven.Columns
public import PrismProofs.Seven.FaceLines

@[expose] public section

/-! On intersections of seven half-spaces, the intrinsic surface content
equals the sum of the two-dimensional Lebesgue measures of the faces. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Seven
open Faces

theorem surface_eq_facetArea {p : Label → Space} {b : Label → ℝ}
    (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hp : IsCompact (body p b)) (h : (interior (body p b)).Nonempty) :
    surface (body p b) = facetArea p b := by
  have hK : SevenPlanes (body p b) := ⟨hp,h,p,b,hu,hi,rfl⟩
  have hV : Tendsto (fun t => (vol3 (body p b)-vol3 (erosion (body p b) t))/t)
      (𝓝[>] 0) (𝓝 (surface (body p b))) := hK.limit
  refine le_antisymm (le_of_tendsto hV ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← skin_volume hu hp ht,div_le_iff₀ ht,mul_comm]
    exact skin_upper hu hp ht
  · have hL : Tendsto (fun n => ∑ i, (volume (trimmed p b i (width n))).toReal) atTop
        (𝓝 (facetArea p b)) :=
      tendsto_finsetSum _ fun i _ => trimmed_limit hu hi h hp i
    apply le_of_tendsto_of_tendsto' hL (hV.comp width_zero)
    intro n
    dsimp only [Function.comp_apply]
    rw [← skin_volume hu hp (width_pos n),le_div_iff₀ (width_pos n),mul_comm]
    exact skin_lower hu hp (width_pos n)

end Seven
