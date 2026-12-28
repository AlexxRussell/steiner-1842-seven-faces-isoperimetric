module

public import PrismProofs.Seven.Theorem

@[expose] public section

/-! The prescribed-volume form, including existence at each positive volume. -/
open Real
noncomputable section
namespace Seven

theorem prism_of_volume {V : ℝ} (hV : 0 < V) :
    ∃ K : Set Space, IsOptimalPrism K ∧ vol3 K = V := by
  obtain ⟨p,hp⟩ := exists_regular
  have hQ : 0 < vol3 (cut p unitLevels) :=
    body_pos (b:=unitLevels) (fun _ => zero_lt_one) hp.compact
  let r := (V / vol3 (cut p unitLevels)) ^ ((3:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hV hQ) _
  have he : r^3 = V / vol3 (cut p unitLevels) := by
    unfold r
    exact Real.rpow_inv_natCast_pow (div_pos hV hQ).le (by decide : 3 ≠ 0)
  refine ⟨move 0 (body p (fun _ => r)),(prism_iff _).mpr ⟨p,0,r,hp,hr,rfl⟩,?_⟩
  rw [vol_move,volume_dilation p hr,he,div_mul_cancel₀ _ hQ.ne']

theorem at_volume (H : LocalBounds) {V : ℝ} (hV : 0 < V) :
    ∃ P : Set Space, SevenPlanes P ∧ IsOptimalPrism P ∧ vol3 P = V ∧
      ∀ K : Set Space, SevenPlanes K → vol3 K = V →
      surface P ≤ surface K ∧ (surface P = surface K ↔ IsOptimalPrism K) := by
  obtain ⟨P,hP,hp⟩ := prism_of_volume hV
  refine ⟨P,hP.planes,hP,hp,?_⟩
  intro K hK hk
  have he := sufficiency H hP
  rw [hp,← hk] at he
  refine ⟨cube_strict.le_iff_le.mp (he.le.trans (inequality H hK)),?_,?_⟩
  · intro hh
    apply necessity H hK
    rwa [← hh]
  · intro hh
    exact cube_strict.injective (he.trans (sufficiency H hh).symm)

theorem prism_of_area {F : ℝ} (hF : 0 < F) :
    ∃ K : Set Space, IsOptimalPrism K ∧ surface K = F := by
  obtain ⟨p,hp⟩ := exists_regular
  have hQ : 0 < vol3 (cut p unitLevels) :=
    body_pos (b:=unitLevels) (fun _ => zero_lt_one) hp.compact
  let r := √(F/(3*vol3 (cut p unitLevels)))
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  have he : r^2 = F/(3*vol3 (cut p unitLevels)) := sq_sqrt (by positivity)
  refine ⟨move 0 (body p (fun _ => r)),(prism_iff _).mpr ⟨p,0,r,hp,hr,rfl⟩,?_⟩
  have hl := limit_of_area hp.unit (area_dilation p hr)
  rw [surface_move,hl.value,he]
  field_simp

theorem at_area (H : LocalBounds) {F : ℝ} (hF : 0 < F) :
    ∃ P : Set Space, SevenPlanes P ∧ IsOptimalPrism P ∧ surface P = F ∧
      ∀ K : Set Space, SevenPlanes K → surface K = F →
      vol3 K ≤ vol3 P ∧ (vol3 K = vol3 P ↔ IsOptimalPrism K) := by
  obtain ⟨P,hP,hp⟩ := prism_of_area hF
  refine ⟨P,hP.planes,hP,hp,?_⟩
  intro K hK hk
  have he := sufficiency H hP
  rw [hp,← hk] at he
  have ht : 0 < 270*tan (π/5) := by
    rw [show tan (π/5) = tan5 from Near.t_tan]
    exact mul_pos (by norm_num) Near.t_pos
  have hh := (inequality H hK).trans_eq he
  have hle := le_of_mul_le_mul_left hh ht
  have ha := (geometric_solution H hP.planes).2.1
  have hb := (geometric_solution H hK).2.1
  refine ⟨by nlinarith only [hle,ha,hb],?_,?_⟩
  · intro h
    apply necessity H hK
    rwa [h]
  · intro h
    have heq := mul_left_cancel₀ ht.ne' (he.symm.trans (sufficiency H h))
    nlinarith only [heq,ha,hb]

end Seven
