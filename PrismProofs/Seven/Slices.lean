module

public import PrismProofs.Seven.Dilation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! Projection to a line. A level set is a null plane, so the two
closed half-spaces split volume additively and continuously. -/
open Set MeasureTheory Filter
open scoped Topology Pointwise InnerProductSpace ENNReal
noncomputable section
namespace Seven.Slices

variable {A B : Set Space} {u : Space} {s t x : ℝ}

def below (u : Space) (A : Set Space) (t : ℝ) :=
  A ∩ {x | ⟪u,x⟫_ℝ ≤ t}

def mass (u : Space) (A : Set Space) (t : ℝ) := erosionRoot (below u A t)

theorem plane_null (hu : ⟪u,u⟫_ℝ = 1) (t : ℝ) :
    volume {x : Space | ⟪u,x⟫_ℝ = t} = 0 := by
  let H : AffineSubspace ℝ Space := {
    carrier := {x : Space | ⟪u,x⟫_ℝ = t}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      change ⟪u,x⟫_ℝ = t at hx
      change ⟪u,y⟫_ℝ = t at hy
      change ⟪u,z⟫_ℝ = t at hz
      change ⟪u,c • (x-y) + z⟫_ℝ = t
      rw [inner_add_right,real_inner_smul_right,inner_sub_right,hx,hy,hz]
      ring }
  apply Measure.addHaar_affineSubspace volume H
  intro he
  have h : (t+1) • u ∈ H := by rw [he]; trivial
  change ⟪u,(t+1) • u⟫_ℝ = t at h
  rw [real_inner_smul_right,hu] at h
  linarith

theorem compact (hA : IsCompact A) (u : Space) (t : ℝ) : IsCompact (below u A t) :=
  hA.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)

theorem split (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (t : ℝ) :
    vol3 (below u A t) + vol3 (below (-u) A (-t)) = vol3 A := by
  have hu' : below u A t ∪ below (-u) A (-t) = A := by
    ext x
    simp only [below,mem_union,mem_inter_iff,mem_ofPred_eq,inner_neg_left,neg_le_neg_iff]
    exact ⟨fun h => h.elim And.left And.left,fun hx =>
      (le_total ⟪u,x⟫_ℝ t).imp (And.intro hx) (And.intro hx)⟩
  have hd : AEDisjoint volume (below u A t) (below (-u) A (-t)) := by
    apply measure_mono_null _ (plane_null hu t)
    intro y hy
    have hlo : -⟪u,y⟫_ℝ ≤ -t := by rw [← inner_neg_left]; exact hy.2.2
    exact le_antisymm hy.1.2 (neg_le_neg_iff.mp hlo)
  have h := measureReal_union₀ (compact hA (-u) (-t)).measurableSet.nullMeasurableSet hd
    (compact hA u t).measure_ne_top (compact hA (-u) (-t)).measure_ne_top
  rw [hu'] at h
  exact h.symm

theorem map_Iic (A : Set Space) (u : Space) (c t : ℝ) :
    ((volume.restrict A).map (fun x : Space => ⟪u,x⟫_ℝ + c)) (Iic t) =
    volume (below u A (t-c)) := by
  have hc : Measurable (fun x : Space => ⟪u,x⟫_ℝ + c) := by fun_prop
  rw [Measure.map_apply hc measurableSet_Iic,
    Measure.restrict_apply (hc measurableSet_Iic),inter_comm]
  congr 1
  ext x
  simp only [below,mem_inter_iff,mem_preimage,mem_Iic,mem_ofPred_eq,le_sub_iff_add_le]

theorem continuous_below (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (b : ℝ) :
    ContinuousOn (fun t => vol3 (below u A t)) (Iic b) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_ne_top
  let ν := (volume.restrict A).map (fun x : Space => ⟪u,x⟫_ℝ + (0:ℝ))
  have hc : Measurable (fun x : Space => ⟪u,x⟫_ℝ + (0:ℝ)) := by fun_prop
  let : NullSingletonClass ν := by
    constructor
    intro t
    change (volume.restrict A).map _ {t} = 0
    rw [Measure.map_apply hc (measurableSet_singleton _),
      Measure.restrict_apply (hc (measurableSet_singleton _))]
    apply measure_mono_null _ (plane_null hu t)
    intro x hx
    simpa using hx.1
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Iic b) ν := integrableOn_const (by finiteness)
  refine hi.continuousOn_Iic_primitive_Iic.congr ?_
  intro t _
  dsimp only
  rw [setIntegral_one_eq_measureReal,measureReal_def]
  unfold ν
  rw [map_Iic,sub_zero]
  rfl

theorem exists_mass (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A)
    (hx : x ∈ Ioo 0 (erosionRoot A)) : ∃ t, mass u A t = x := by
  have hn : A.Nonempty := by
    by_contra he
    have hz : vol3 A = 0 := by simp [vol3,Set.not_nonempty_iff_eq_empty.mp he]
    have hp := cube_strict (hx.1.trans hx.2)
    change (0:ℝ)^3 < erosionRoot A^3 at hp
    rw [erosionRoot_cube,hz] at hp
    norm_num at hp
  have hc : Continuous (fun y : Space => ⟪u,y⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨y,hy,hlo⟩ := hA.exists_isMinOn hn hc.continuousOn
  obtain ⟨z,hz,hhi⟩ := hA.exists_isMaxOn hn hc.continuousOn
  let a := ⟪u,y⟫_ℝ-1
  let b := ⟪u,z⟫_ℝ
  have h₁ : below u A a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have ht : ⟪u,q⟫_ℝ ≤ ⟪u,y⟫_ℝ - 1 := hq.2
    have hh : ⟪u,y⟫_ℝ ≤ ⟪u,q⟫_ℝ := hlo hq.1
    linarith
  have h₂ : below u A b = A := inter_eq_self_of_subset_left (fun _ h => hhi h)
  have hab : a ≤ b := (sub_le_self _ zero_le_one).trans (hhi hy)
  have ht : x^3 ∈ Icc (vol3 (below u A a)) (vol3 (below u A b)) := by
    rw [h₁,h₂,← erosionRoot_cube A]
    exact ⟨by simpa [vol3] using (cube_strict hx.1).le,(cube_strict hx.2).le⟩
  obtain ⟨t,_,he⟩ := intermediate_value_Icc hab
    ((continuous_below hu hA b).mono Icc_subset_Iic_self) ht
  refine ⟨t,cube_strict.injective ?_⟩
  change erosionRoot (below u A t)^3 = x^3
  rwa [erosionRoot_cube]

theorem mono (hA : IsCompact A) (u : Space) : Monotone (mass u A) :=
  fun _ t h => erosionRoot_mono (fun _ hx => ⟨hx.1,le_trans hx.2 h⟩) (compact hA u t)

theorem le_total_mass (hA : IsCompact A) (u : Space) (t : ℝ) :
    mass u A t ≤ erosionRoot A :=
  erosionRoot_mono inter_subset_left hA

theorem ne_of_pos (h : 0 < mass u A s) : (below u A s).Nonempty := by
  by_contra hn
  have hh := cube_strict h
  change (0:ℝ)^3 < erosionRoot (below u A s)^3 at hh
  rw [erosionRoot_cube,Set.not_nonempty_iff_eq_empty.mp hn] at hh
  simp [vol3] at hh

theorem part_sum (hA : IsCompact A) (hB : IsCompact B) (hs : 0 < mass u A s)
    (ht : 0 < mass u B t) :
    mass u A s + mass u B t ≤ mass u (A+B) (s+t) := by
  apply (root_add (ne_of_pos hs) (compact hA u s) (ne_of_pos ht) (compact hB u t)).trans
  refine erosionRoot_mono ?_ (compact (hA.add hB) u (s+t))
  rintro _ ⟨y,hy,z,hz,rfl⟩
  exact ⟨⟨y,hy.1,z,hz.1,rfl⟩,by change ⟪u,y+z⟫_ℝ ≤ s+t; rw [inner_add_right]; exact add_le_add hy.2 hz.2⟩

end Seven.Slices
