module

public import PrismProofs.Seven.Intrinsic
public import PrismProofs.Seven.Model
public import PrismProofs.Seven.Dilation

@[expose] public section

/-! A right prism over a regular pentagon with height twice the apothem. -/
open Real Filter Set
open scoped InnerProductSpace Topology Pointwise
noncomputable section
namespace Seven

def IsOptimalPrism (K : Set Space) : Prop :=
  ∃ (c z e : Space) (r : ℝ), 0 < r ∧ Axes z e ∧
    K = {x | |⟪z,x-c⟫_ℝ| ≤ r ∧
      ∀ k : ℕ, k < 5 → ⟪point z e (k*(2*(π/5))),x-c⟫_ℝ ≤ r}

variable {p : Label → Space} {K : Set Space} {r : ℝ} {z e : Space}

theorem move_regular (hp : range p = (prismNormals z e : Set Space))
    (c : Space) (r : ℝ) :
    move c (body p (fun _ => r)) =
    {x | |⟪z,x-c⟫_ℝ| ≤ r ∧ ∀ k : ℕ, k < 5 → ⟪point z e (k*delta),x-c⟫_ℝ ≤ r} := by
  ext x
  simp only [mem_move,mem_ofPred_eq,abs_le]
  constructor
  · intro hx
    have h (v : Space) (hv : v ∈ prismNormals z e) : ⟪v,x-c⟫_ℝ ≤ r := by
      obtain ⟨i,rfl⟩ := (show v ∈ range p by rwa [hp])
      exact hx i
    have hn := h (-z) (mem_prismNormals.mpr (Or.inr (Or.inl rfl)))
    rw [inner_neg_left] at hn
    refine ⟨⟨by linarith,h z (mem_prismNormals.mpr (Or.inl rfl))⟩,?_⟩
    exact fun k hk => h _ (mem_prismNormals.mpr
      (Or.inr (Or.inr (mem_belt.mpr ⟨k,hk,rfl⟩))))
  · rintro ⟨⟨hl,hu⟩,hm⟩ i
    have hi : p i ∈ prismNormals z e := by
      change p i ∈ (prismNormals z e : Set Space)
      rw [← hp]
      exact ⟨i,rfl⟩
    rcases mem_prismNormals.mp hi with h|h|h
    · rw [h];exact hu
    · rw [h,inner_neg_left]; linarith
    · obtain ⟨k,hk,he⟩ := mem_belt.mp h
      rw [← he]
      exact hm k hk

theorem constant_dilation (p : Label → Space) (hr : 0 < r) :
    r • cut p unitLevels = body p (fun _ => r) := by
  change r • body p unitLevels = _
  rw [dilate_cut p unitLevels hr]
  simp [unitLevels]

theorem prism_iff (K : Set Space) :
    IsOptimalPrism K ↔ ∃ (p : Label → Space) (c : Space) (r : ℝ), Regular p ∧
      0 < r ∧ K = move c (body p (fun _ => r)) := by
  constructor
  · rintro ⟨c,z,e,r,hr,h,rfl⟩
    obtain ⟨p,hp⟩ := h.enumerate
    exact ⟨p,c,r,⟨z,e,h,hp⟩,hr,(move_regular hp c r).symm⟩
  · rintro ⟨p,c,r,⟨z,e,h,hp⟩,hr,rfl⟩
    exact ⟨c,z,e,r,hr,h,move_regular hp c r⟩

theorem IsOptimalPrism.planes (h : IsOptimalPrism K) : SevenPlanes K := by
  obtain ⟨p,c,r,hp,hr,rfl⟩ := (prism_iff K).mp h
  exact seven_of_translation hp.unit hp.injective (fun _ => hr)
    (by rw [← constant_dilation p hr]; exact hp.compact.smul r) c

theorem prism_exists : ∃ K : Set Space, IsOptimalPrism K := by
  obtain ⟨p,hp⟩ := exists_regular
  exact ⟨_,(prism_iff _).mpr ⟨p,0,1,hp,zero_lt_one,rfl⟩⟩

theorem volume_dilation (p : Label → Space) (hr : 0 < r) :
    vol3 (body p (fun _ => r)) = r^3 * vol3 (cut p unitLevels) := by
  rw [← constant_dilation p hr,← erosionRoot_cube,erosionRoot_smul _ hr.le,
    mul_pow,erosionRoot_cube]

theorem area_dilation (p : Label → Space) (hr : 0 < r) :
    hasArea p (fun _ => r) (3*r^2 * vol3 (cut p unitLevels)) := by
  let f := fun t : ℝ => (3*r^2-3*r*t+t^2)*vol3 (cut p unitLevels)
  have hf : Continuous f := by unfold f;fun_prop
  have h : Tendsto f (𝓝[>] 0) (𝓝 (3*r^2 * vol3 (cut p unitLevels))) := by
    simpa [f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  rw [volume_dilation p hr,volume_dilation p (sub_pos.mpr ht.2)]
  unfold f
  field_simp [ht.1.ne']
  ring

end Seven
