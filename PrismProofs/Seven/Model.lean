module

public import PrismProofs.Seven.Sector
public import PrismProofs.Seven.Support
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! Existence of the regular prism and a matching upper bound. Each point
belongs to a sector at a side normal maximizing its scalar product. -/
open Real Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Seven
open SweepChoices

variable {z e x : Space} {p : Label → Space}

theorem Axes.neighbours (h : Axes z e) (hx : x ∈ belt z e) :
    point z x delta ∈ belt z e ∧ point z x (-delta) ∈ belt z e := by
  obtain ⟨k,hk,rfl⟩ := mem_belt.mp hx
  rw [h.add_angle,h.add_angle]
  constructor
  · by_cases ha : k = 4
    · subst k
      refine mem_belt.mpr ⟨0,by decide,?_⟩
      push_cast
      rw [show 4*delta+delta = 0 + 2*π by linarith only [five_delta],zero_mul]
      simp [point]
    · exact mem_belt.mpr ⟨k+1,by omega,by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]⟩
  · by_cases ha : k = 0
    · subst k
      refine mem_belt.mpr ⟨4,by decide,?_⟩
      push_cast
      rw [show 4*delta = (0*delta + -delta) + 2*π by linarith only [five_delta]]
      simp only [point,cos_add_two_pi,sin_add_two_pi]
    · refine mem_belt.mpr ⟨k-1,by omega,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,sub_mul,one_mul,sub_eq_add_neg]

theorem sector_bound {y : Space}
    (hn : ⟪point z y delta,x⟫_ℝ ≤ ⟪y,x⟫_ℝ)
    (hp : ⟪point z y (-delta),x⟫_ℝ ≤ ⟪y,x⟫_ℝ) :
    0 ≤ ⟪y,x⟫_ℝ ∧ ⟪tangent z y,x⟫_ℝ ∈ Icc (-tan5*⟪y,x⟫_ℝ) (tan5*⟪y,x⟫_ℝ) := by
  simp only [point,cos_neg,sin_neg,inner_add_left,real_inner_smul_left] at hn hp
  have he := congrArg (· * ⟪y,x⟫_ℝ) sin_delta_t
  have hl : -tan5*⟪y,x⟫_ℝ ≤ ⟪tangent z y,x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ sin_delta_pos
    linarith only [he,hp]
  have hr : ⟪tangent z y,x⟫_ℝ ≤ tan5*⟪y,x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ sin_delta_pos
    linarith only [he,hn]
  exact ⟨nonneg_of_mul_nonneg_right (by linarith only [hl,hr] :
    0 ≤ tan5*⟪y,x⟫_ℝ) Near.t_pos,hl,hr⟩

theorem in_union (h : Axes z e) (he : Set.range p = (prismNormals z e : Set Space)) :
    cut p unitLevels ⊆ ⋃ y ∈ belt z e, sector z y := by
  intro x hx
  have hu (v : Space) (hv : v ∈ prismNormals z e) : ⟪v,x⟫_ℝ ≤ 1 := by
    obtain ⟨i,hi⟩ := (show v ∈ Set.range p by rwa [he])
    subst v
    exact hx i
  have ht := hu z (mem_prismNormals.mpr (Or.inl rfl))
  have hb := hu (-z) (mem_prismNormals.mpr (Or.inr (Or.inl rfl)))
  rw [inner_neg_left] at hb
  have hne := Finset.card_pos.mp (show 0 < (belt z e).card by rw [h.belt_card];decide)
  obtain ⟨y,hy,hm⟩ := (belt z e).exists_max_image (fun v => ⟪v,x⟫_ℝ) hne
  obtain ⟨hl,hr⟩ := h.neighbours hy
  obtain ⟨ha,hc⟩ := sector_bound (hm _ hl) (hm _ hr)
  exact mem_iUnion₂.mpr ⟨y,hy,in_sector (h.belt_axes hy)
    ⟨ha,hu y (mem_prismNormals.mpr (Or.inr (Or.inr hy)))⟩ hc ⟨by linarith,ht⟩⟩

theorem Regular.compact (hp : Regular p) : IsCompact (cut p unitLevels) := by
  obtain ⟨z,e,h,he⟩ := hp
  have hc : IsCompact (⋃ y ∈ belt z e, sector z y) :=
    (belt z e).isCompact_biUnion fun y _ => sector_compact z y
  exact hc.of_isClosed_subset (body_closed p unitLevels) (in_union h he)

theorem Regular.upper (hp : Regular p) : vol3 (cut p unitLevels) ≤ 10*tan5 := by
  obtain ⟨z,e,h,he⟩ := hp
  have hc : IsCompact (⋃ y ∈ belt z e, sector z y) :=
    (belt z e).isCompact_biUnion fun y _ => sector_compact z y
  calc
    _ ≤ volume.real (⋃ y ∈ belt z e, sector z y) := measureReal_mono (in_union h he) hc.measure_ne_top
    _ ≤ ∑ y ∈ belt z e, volume.real (sector z y) := measureReal_biUnion_finset_le _ _
    _ = ∑ _y ∈ belt z e, 2*tan5 :=
      Finset.sum_congr rfl fun _ hy => sector_volume (h.belt_axes hy)
    _ = _ := by rw [Finset.sum_const,h.belt_card,nsmul_eq_mul]; push_cast; ring

theorem Regular.unit (hp : Regular p) (i : Label) : ‖p i‖ = 1 := by
  obtain ⟨z,e,h,he⟩ := hp
  have hm : p i ∈ prismNormals z e := by
    change p i ∈ (prismNormals z e : Set Space)
    rw [← he]
    exact ⟨i,rfl⟩
  have hx : ⟪p i,p i⟫_ℝ = 1 := by
    rcases mem_prismNormals.mp hm with hi|hi|hi
    · rw [hi,h.zz]
    · rw [hi,inner_neg_left,inner_neg_right,neg_neg,h.zz]
    · exact (h.belt_axes hi).ee
  rw [real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg (p i)]

theorem Regular.injective (hp : Regular p) : Function.Injective p := by
  classical
  obtain ⟨z,e,h,he⟩ := hp
  have hh : Finset.univ.image p = prismNormals z e := by
    apply Finset.coe_injective
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,he]
  have hi : Set.InjOn p (↑(Finset.univ : Finset Label) : Set Label) :=
    Finset.card_image_iff.mp (by rw [hh,h.prism_card];simp [Label])
  exact fun _ _ h' => hi (Finset.mem_univ _) (Finset.mem_univ _) h'

theorem Regular.normals (hp : Regular p) : Normal p :=
  Seven.normals hp.unit hp.injective (b:=unitLevels) (fun _ => zero_lt_one) hp.compact

theorem Axes.enumerate (h : Axes z e) : ∃ p : Label → Space,
    Set.range p = (prismNormals z e : Set Space) := by
  let F := (Finset.equivFinOfCardEq h.prism_card).symm
  refine ⟨fun i => (F i).val,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (F i).property
  · intro hx
    obtain ⟨i,hi⟩ := F.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem exists_regular : ∃ p, Regular p := by
  let z : Space := EuclideanSpace.single 0 1
  let e : Space := EuclideanSpace.single 1 1
  have h : Axes z e := by
    constructor <;> simp [z,e,EuclideanSpace.inner_single_left]
  obtain ⟨p,hp⟩ := h.enumerate
  exact ⟨p,z,e,h,hp⟩

end Seven
