module

public import PrismProofs.Seven.Support

@[expose] public section

/-! Intrinsic surface content. The defining limit is taken through
positive radii. The intersection presentation need not be irredundant. -/
open Filter Set MeasureTheory Metric
open scoped Topology Pointwise InnerProductSpace
noncomputable section
namespace Seven

def SevenPlanes (K : Set Space) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧
  ∃ (p : Label → Space) (b : Label → ℝ),
    (∀ i, ‖p i‖ = 1) ∧ Function.Injective p ∧ K = body p b

def erosion (K : Set Space) (t : ℝ) := {x | closedBall x t ⊆ K}
def surface (K : Set Space) :=
  limUnder (𝓝[>] (0:ℝ)) (fun t => (vol3 K - vol3 (erosion K t))/t)

def SurfaceLimit (K : Set Space) (F : ℝ) : Prop :=
  Tendsto (fun t => (vol3 K - vol3 (erosion K t))/t) (𝓝[>] 0) (𝓝 F)

def move (c : Space) (K : Set Space) := (fun x => x+c) '' K

theorem mem_move {x c : Space} {K : Set Space} :
    x ∈ move c K ↔ x-c ∈ K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [add_sub_cancel_right]
  · intro h
    exact ⟨x-c,h,sub_add_cancel x c⟩

theorem move_zero (K : Set Space) : move 0 K = K := by simp [move]
theorem move_move (c d : Space) (K : Set Space) :
    move d (move c K) = move (c+d) K := by
  ext x
  rw [mem_move,mem_move,mem_move,sub_sub,add_comm d c]

theorem vol_move (c : Space) (K : Set Space) : vol3 (move c K) = vol3 K := by
  rw [vol3,move,image_add_right,measure_preimage_add_right]
  rfl

theorem erosion_move (c : Space) (K : Set Space) (t : ℝ) :
    erosion (move c K) t = move c (erosion K t) := by
  ext x
  rw [mem_move]
  constructor
  · intro hx y hy
    have hs : y+c ∈ closedBall x t := by
      rw [mem_closedBall,dist_eq_norm] at hy ⊢
      rwa [show y+c-x = y-(x-c) by abel]
    have hm := mem_move.mp (hx hs)
    rwa [add_sub_cancel_right] at hm
  · intro hx y hy
    apply mem_move.mpr
    apply hx
    rwa [mem_closedBall,dist_sub_right,← mem_closedBall]

theorem surface_move (c : Space) (K : Set Space) : surface (move c K) = surface K := by
  simp only [surface,erosion_move,vol_move]

theorem SurfaceLimit.move_right {K : Set Space} {F : ℝ} (hF : SurfaceLimit K F)
    (c : Space) : SurfaceLimit (move c K) F := by
  simpa only [SurfaceLimit,erosion_move,vol_move] using hF

theorem SurfaceLimit.value {K : Set Space} {F : ℝ} (hF : SurfaceLimit K F) :
    surface K = F := Filter.Tendsto.limUnder_eq hF

variable {p : Label → Space} {b : Label → ℝ} {K : Set Space} {F : ℝ}

theorem limit_of_area (hu : ∀ i, ‖p i‖ = 1) (hF : hasArea p b F) :
    SurfaceLimit (body p b) F := by
  apply Filter.Tendsto.congr' _ hF
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [erosion_eq_closedBall_centres hu b ht.le]
  rfl

theorem shift_body (p : Label → Space) (b : Label → ℝ) (c : Space) :
    move c (body p b) = body p (fun i => b i + ⟪p i,c⟫_ℝ) := by
  ext x
  rw [mem_move]
  simp only [body,mem_ofPred_eq,inner_sub_right,sub_le_iff_le_add]

theorem recenter (h : SevenPlanes K) :
    ∃ (p : Label → Space) (b : Label → ℝ) (c : Space),
    (∀ i, ‖p i‖ = 1) ∧ Function.Injective p ∧ (∀ i, 0 < b i) ∧
    IsCompact (body p b) ∧ K = move c (body p b) := by
  obtain ⟨hc,⟨c,hi⟩,p,b,hp,hin,rfl⟩ := h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  refine ⟨p,fun i => b i + ⟪p i,-c⟫_ℝ,c,hp,hin,?_,?_,?_⟩
  · intro i
    have hx : c + (ε/2) • p i ∈ ball c ε := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hp,Real.norm_eq_abs,
        abs_of_pos (half_pos hε),mul_one]
      exact half_lt_self hε
    have hm := he hx i
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp] at hm
    change 0 < b i + ⟪p i,-c⟫_ℝ
    rw [inner_neg_right]
    linarith
  · rw [← shift_body]
    exact hc.image (continuous_id.add continuous_const)
  · rw [← shift_body,move_move,neg_add_cancel,move_zero]

theorem SevenPlanes.limit (h : SevenPlanes K) : SurfaceLimit K (surface K) := by
  obtain ⟨p,b,c,hu,_,hb,hp,rfl⟩ := recenter h
  obtain ⟨F,hF⟩ := area_exists hb hp
  have hl := (limit_of_area hu hF).move_right c
  rw [hl.value]
  exact hl

theorem seven_of_translation (hu : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p)
    (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) (c : Space) :
    SevenPlanes (move c (body p b)) := by
  refine ⟨hp.image (continuous_id.add continuous_const),⟨c,?_⟩,p,_,hu,hi,shift_body p b c⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hh : Tendsto (fun x : Space => x-c) (𝓝 c) (𝓝 0) := by
    have hh' : Continuous (fun x : Space => x-c) := by fun_prop
    simpa only [sub_self] using hh'.tendsto c
  have hm := hh (mem_interior_iff_mem_nhds.mp (body_interior hb p))
  exact Filter.mem_of_superset hm fun _ h => mem_move.mpr h

end Seven
