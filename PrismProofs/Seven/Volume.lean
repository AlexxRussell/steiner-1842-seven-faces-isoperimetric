module

public import PrismProofs.Seven.Angles
public import PrismProofs.Seven.Pieces
public import PrismProofs.Seven.Erosion
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! A disjoint packing of the polar body by open tetrahedra. Their
volumes already suffice for the lower bound. -/

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {v : Triple → Space}
    {T : Finset Triple} {rev : Dart → Dart} {a : Dart}

def Dart.region (p : Label → Space) (v : Triple → Space) (rev : Dart → Dart)
    (a : Dart) : Set Space := piece (p a.i) (v a.tri) (v (rev a).tri)

theorem Dart.ridge (hv : dual p T v) (hr : flipped p T rev) (ha : a ∈ darts p T) :
    Ridge p a.i a.j (v a.tri) (v (rev a).tri) := by
  have h := hv _ (mem_darts.mp ha).1
  obtain ⟨hb,hi,hj,_⟩ := hr a ha
  have k := hv _ (mem_darts.mp hb).1
  refine ⟨(Dart.distinct (mem_darts.mp ha).2).1,h.1,k.1,h.2 _ a.i_mem,?_,
    h.2 _ a.j_mem,?_⟩
  · exact k.2 _ (hj ▸ (rev a).j_mem)
  · exact k.2 _ (hi ▸ (rev a).i_mem)

theorem Dart.paid_pair (P : Normal p) (hv : dual p T v) (hr : flipped p T rev)
    (ha : a ∈ darts p T) :
    a.paid p v + (rev a).paid p v ≤ 6 * volume.real (a.region p v rev) := by
  have h := Dart.ridge hv hr ha
  have corner := Dart.corner P hv ha
  have hi := (hr a ha).2.1
  have hj := (hr a ha).2.2.1
  unfold Dart.region Dart.paid
  rw [piece_volume,hi,hj]
  exact pair_paid_le corner h.iw h.jw (h.second a.k)

theorem volume_lower (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) :
    ∑ a ∈ darts p (cells p b), a.paid p v ≤ 3 * vol3 (cut p unitLevels) := by
  let S := darts p (cells p b)
  let f := fun a : Dart => a.region p v rev
  have inside (a : Dart) (h : a ∈ S) (x : Space) (hx : x ∈ f a) :
      x ∈ cut p unitLevels ∧ Owner p x a.i a.j :=
    (Dart.ridge hv hr h).owner P.toNormal hx
  have sub (a : Dart) (h : a ∈ S) : f a ⊆ cut p unitLevels :=
    fun x hx => (inside a h x hx).1
  have disj : Set.PairwiseDisjoint (↑S) f := by
    intro a ha a' ha' ne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hu := (inside a ha x hx).2.unique (inside a' ha' x hx').2
    exact ne (edge_unique P ha ha' hu.1 hu.2)
  have fin : volume (cut p unitLevels) ≠ ∞ := P.compact.measure_lt_top.ne
  have hfin (a : Dart) (ha : a ∈ S) : volume (f a) ≠ ∞ :=
    ne_top_of_le_ne_top fin (measure_mono (sub a ha))
  have hm (a : Dart) (_h : a ∈ S) : MeasurableSet (f a) := piece_measurable _ _ _
  have hu : ⋃ a ∈ S, f a ⊆ cut p unitLevels :=
    Set.iUnion₂_subset (fun a ha => sub a ha)
  have bound : ∑ a ∈ S, volume.real (f a) ≤ vol3 (cut p unitLevels) := by
    rw [← measureReal_biUnion_finset disj hm hfin]
    exact measureReal_mono hu fin
  have hh : 2 * ∑ a ∈ S, a.paid p v ≤ 6 * vol3 (cut p unitLevels) := by
    calc
      _ = ∑ a ∈ S, (a.paid p v + (rev a).paid p v) := by
        rw [sum_add_distrib,two_mul]
        exact congrArg (_ + ·) (sum_rev hr (fun a => a.paid p v)).symm
      _ ≤ ∑ a ∈ S, 6 * volume.real (f a) :=
        sum_le_sum (fun _ ha => Dart.paid_pair P.toNormal hv hr ha)
      _ = 6 * ∑ a ∈ S, volume.real (f a) := by rw [mul_sum]
      _ ≤ 6 * vol3 (cut p unitLevels) := mul_le_mul_of_nonneg_left bound (by norm_num)
  change ∑ a ∈ S, a.paid p v ≤ _
  linarith

end Seven
