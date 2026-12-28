module

public import PrismProofs.Seven.Prism
public import PrismProofs.Seven.Bound
public import PrismProofs.Seven.Translation
public import PrismProofs.Seven.Rigidity

@[expose] public section

/-! The geometric proof, with the scalar estimates as the only remaining input. -/
open Real Set
open scoped Pointwise
noncomputable section
namespace Seven

variable {K : Set Space}

theorem inequality (H : LocalBounds) (h : SevenPlanes K) :
    270*tan (π/5) * vol3 K ^ 2 ≤ surface K ^ 3 := by
  obtain ⟨p,b,c,hu,hi,hb,hp,rfl⟩ := recenter h
  obtain ⟨F,hF⟩ := area_exists hb hp
  have hl := (limit_of_area hu hF).move_right c
  rw [hl.value,vol_move]
  exact isoperimetric H hu hi hb hp hF

theorem necessity (H : LocalBounds) (h : SevenPlanes K)
    (he : surface K ^ 3 = 270*tan (π/5) * vol3 K ^ 2) : IsOptimalPrism K := by
  obtain ⟨p,b,c,hu,hi,hb,hp,rfl⟩ := recenter h
  obtain ⟨F,hF⟩ := area_exists hb hp
  have hl := (limit_of_area hu hF).move_right c
  rw [hl.value,vol_move] at he
  obtain ⟨he₁,he₂⟩ := equality_reduction H hu hi hb hp hF he
  have hQ := normals hu hi hb hp
  have hreg := regular_of_min H hQ he₂
  obtain ⟨r,hr,v,hv⟩ := equality_tangent hb hp hQ hF he₁
  refine (prism_iff _).mpr ⟨p,v+c,r,hreg,hr,?_⟩
  change body p b = move v (r • cut p unitLevels) at hv
  rw [hv,move_move,constant_dilation p hr]

theorem sufficiency (H : LocalBounds) (h : IsOptimalPrism K) :
    surface K ^ 3 = 270*tan (π/5) * vol3 K ^ 2 := by
  obtain ⟨p,c,r,hp,hr,rfl⟩ := (prism_iff K).mp h
  have he := hp.upper.antisymm (tangent_volume H hp.normals)
  have hl := limit_of_area hp.unit (area_dilation p hr)
  rw [surface_move,hl.value,vol_move,volume_dilation p hr,he,
    show tan (π/5) = tan5 from Near.t_tan]
  ring

theorem geometric_solution (H : LocalBounds) (h : SevenPlanes K) :
    SurfaceLimit K (surface K) ∧ 0 < vol3 K ∧
    270*tan (π/5) * vol3 K ^ 2 ≤ surface K ^ 3 ∧
    (surface K ^ 3 = 270*tan (π/5) * vol3 K ^ 2 ↔ IsOptimalPrism K) := by
  refine ⟨h.limit,?_,inequality H h,necessity H h,sufficiency H⟩
  obtain ⟨p,b,c,_,_,hb,hp,rfl⟩ := recenter h
  rw [vol_move]
  exact body_pos hb hp

end Seven
