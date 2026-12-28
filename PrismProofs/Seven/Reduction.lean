module

public import PrismProofs.Seven.Erosion
public import PrismProofs.Isoperimetric.BrunnMinkowski
public import PrismProofs.Seven.Base

@[expose] public section

noncomputable section
open scoped Topology
open Filter
namespace Seven

def hasArea (p : Label → Space) (b : Label → ℝ) (F : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (vol3 (body p b) -
    vol3 (body p (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 F)

theorem area_exists {p : Label → Space} {b : Label → ℝ}
    (hb : ∀ i, 0 < b i) (hP : IsCompact (body p b)) :
    ∃ F, hasArea p b F :=
  erosion_limit_exists (brunn_minkowski_euclideanSpace (d := 2)) hb hP

theorem area_lower {p : Label → Space} {b : Label → ℝ} {F : ℝ}
    (hb : ∀ i, 0 < b i) (hP : IsCompact (body p b)) (hQ : Normal p)
    (hF : hasArea p b F) : 27 * vol3 (body p b) ^ 2 * vol3 (cut p unitLevels) ≤ F ^ 3 :=
  erosion_inequality (brunn_minkowski_euclideanSpace (d := 2)) hb hP hQ.compact hF

end Seven
