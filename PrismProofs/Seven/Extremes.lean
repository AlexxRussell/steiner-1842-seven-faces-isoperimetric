module

public import PrismProofs.Seven.Base

@[expose] public section

open Finset
noncomputable section
namespace Seven

/-- The set of vertices that are local extrema on the selected face.
The empty face index tests for extrema of the whole polyhedron. -/
def extremes (T : Finset Triple) (up : Triple → Label → Bool)
    (s : Triple) (d : Bool) : Finset Triple := by
  classical
  exact T.filter (fun t => s ⊆ t ∧ ∀ i ∈ t, i ∉ s → up t i = d)

def directions (p : Label → Space) (c : Space) (t : Triple) (i : Label) : Bool := by
  classical
  exact decide (∃ j k : Label, t = {i,j,k} ∧ det (p j) (p k) c * det (p j) (p k) (p i) < 0)

open scoped InnerProductSpace
def goodDir (p : Label → Space) (b : Label → ℝ) (c : Space) : Prop :=
  (∀ i j k, ({i,j,k} : Triple) ∈ cells p b → det (p j) (p k) c ≠ 0) ∧
  (∀ i, ¬ ∃ r : ℝ, c = r • p i) ∧
  (∀ i j, i ≠ j → (∃ v, hit p b {i,j} v) → det (p i) (p j) c ≠ 0)

def maxOn (p : Label → Space) (b : Label → ℝ) (c : Space)
    (s : Triple) (d : Bool) (v : Space) : Prop :=
  hit p b s v ∧ ∀ w, hit p b s w →
    if d then ⟪c,v⟫_ℝ ≤ ⟪c,w⟫_ℝ else ⟪c,w⟫_ℝ ≤ ⟪c,v⟫_ℝ

end Seven
