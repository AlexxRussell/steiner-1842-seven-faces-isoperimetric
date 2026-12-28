module

public import PrismProofs.Seven.Support

@[expose] public section

/-! Equality in the inner parallel volume estimate forces equality
in Brunn–Minkowski at the dilation with matching volume. -/
open Set MeasureTheory Filter
open scoped Topology Pointwise InnerProductSpace
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {F : ℝ}

theorem cube_strict : StrictMono (fun x : ℝ => x^3) :=
  (show Odd 3 from ⟨1,rfl⟩).strictMono_pow

theorem root_pos {A : Set Space} (ha : 0 < vol3 A) : 0 < erosionRoot A := by
  apply cube_strict.lt_iff_lt.mp
  rw [erosionRoot_cube,zero_pow (by decide : 3 ≠ 0)]
  exact ha

theorem cube_volume {A B : Set Space} (h : erosionRoot A = erosionRoot B) :
    vol3 A = vol3 B := by rw [← erosionRoot_cube A,← erosionRoot_cube B,h]

theorem root_add {A B : Set Space} (ha : A.Nonempty) (hA : IsCompact A)
    (hb : B.Nonempty) (hB : IsCompact B) :
    erosionRoot A + erosionRoot B ≤ erosionRoot (A+B) :=
  erosionRoot_add (brunn_minkowski_euclideanSpace (d:=2)) ha hA hb hB

theorem dilate_cut (p : Label → Space) (b : Label → ℝ) {r : ℝ} (hr : 0 < r) :
    r • body p b = body p (fun i => r * b i) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hy i) hr.le
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' _⟩
    intro i
    rw [real_inner_smul_right, inv_mul_le_iff₀ hr]
    exact hx i

theorem root_derivative (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b))
    (hF : hasArea p b F)
    (he : F^3 = 27 * vol3 (body p b)^2 * vol3 (cut p unitLevels)) :
    Tendsto (fun t : ℝ => (erosionRoot (body p b) -
      erosionRoot (body p (fun i => b i - t))) / t) (𝓝[>] 0) (𝓝 (erosionRoot (cut p unitLevels))) := by
  obtain ⟨L,hL⟩ := erosionRoot_slope_limit (brunn_minkowski_euclideanSpace (d:=2)) hb hp
  have hc := erosion_cube_limit (erosionRoot (body p b))
    (fun t => erosionRoot (body p (fun i => b i - t))) hL
  simp only [erosionRoot_cube] at hc
  have hd := tendsto_nhds_unique hF hc
  have hz : F = 3 * erosionRoot (body p b) ^ 2 * erosionRoot (cut p unitLevels) := by
    apply cube_strict.injective
    change F ^ 3 = _ ^ 3
    rw [he,← erosionRoot_cube (body p b),← erosionRoot_cube (cut p unitLevels)]
    ring
  have hx := root_pos (body_pos hb hp)
  have ee := mul_left_cancel₀ (show 3 * erosionRoot (body p b) ^ 2 ≠ 0 by positivity)
    (hd.symm.trans hz)
  rwa [← ee]

theorem add_upper (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) (hQ : Normal p)
    (hF : hasArea p b F)
    (he : F^3 = 27 * vol3 (body p b)^2 * vol3 (cut p unitLevels))
    {r : ℝ} (hr : 0 < r) :
    erosionRoot (body p b + r • cut p unitLevels) ≤
    erosionRoot (body p b) + r * erosionRoot (cut p unitLevels) := by
  let C := body p b + r • cut p unitLevels
  have hc : IsCompact C := hp.add (hQ.compact.smul r)
  have hnc : C.Nonempty := (erosion_nonempty p (fun i => (hb i).le)).add
    (Set.Nonempty.smul_set (erosion_nonempty (b:=unitLevels) p (fun _ => zero_le_one)))
  have hg := root_derivative hb hp hF he
  have hw := (tendsto_const_nhds (x:=erosionRoot (body p b))).add
    ((tendsto_const_nhds (x:=r)).mul hg)
  apply ge_of_tendsto hw
  obtain ⟨e,he',hne⟩ := erosion_interval p hb
  filter_upwards [Ioo_mem_nhdsGT he'] with t ht
  have ht0 := ht.1
  let D := body p (fun i => b i - t)
  have hD : IsCompact D := erosion_compact hp ht0.le
  have hu : 0 < t/r := div_pos ht0 hr
  have hu' : 0 < 1+t/r := by positivity
  have hs : D + (t/r) • C ⊆ (1+t/r) • body p b := by
    rw [dilate_cut p b hu']
    rintro _ ⟨x,hx,_,⟨_,⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩,rfl⟩ i
    rw [inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right]
    calc
      _ ≤ (b i - t) + (t/r) * (b i + r * 1) := add_le_add (hx i)
        (mul_le_mul_of_nonneg_left (add_le_add (hy i)
          (mul_le_mul_of_nonneg_left (hz i) hr.le)) hu.le)
      _ = _ := by field_simp; ring
  have h := (root_add (hne t ht) hD hnc.smul_set (hc.smul (t/r))).trans
    (erosionRoot_mono hs (hp.smul (1+t/r)))
  rw [erosionRoot_smul C hu.le,erosionRoot_smul _ hu'.le] at h
  change erosionRoot C ≤ erosionRoot (body p b) +
    r * ((erosionRoot (body p b) - erosionRoot D) / t)
  field_simp at h ⊢
  linarith only [h]

def EqualSum (A B : Set Space) : Prop :=
  vol3 A = vol3 B ∧ erosionRoot (A+B) = 2 * erosionRoot A

theorem equal_sum (hb : ∀ i, 0 < b i) (hp : IsCompact (body p b)) (hQ : Normal p)
    (hF : hasArea p b F)
    (he : F^3 = 27 * vol3 (body p b)^2 * vol3 (cut p unitLevels)) :
    ∃ r : ℝ, 0 < r ∧ EqualSum (body p b) (body p (fun _ => r)) := by
  have hx := root_pos (body_pos hb hp)
  have hy : 0 < erosionRoot (cut p unitLevels) :=
    root_pos (body_pos (b:=unitLevels) (fun _ => zero_lt_one) hQ.compact)
  let r := erosionRoot (body p b) / erosionRoot (cut p unitLevels)
  have hr : 0 < r := div_pos hx hy
  have hh : r * erosionRoot (cut p unitLevels) = erosionRoot (body p b) :=
    div_mul_cancel₀ _ hy.ne'
  have eq : r • cut p unitLevels = body p (fun _ => r) := by
    change r • body p unitLevels = _
    rw [dilate_cut p unitLevels hr]
    simp [unitLevels]
  refine ⟨r,hr,?_⟩
  rw [← eq]
  have hm := (erosionRoot_smul (cut p unitLevels) hr.le).trans hh
  refine ⟨cube_volume hm.symm,?_⟩
  have hi := add_upper hb hp hQ hF he hr
  have lo := root_add (erosion_nonempty p (fun i => (hb i).le)) hp
    (Set.Nonempty.smul_set (erosion_nonempty (b:=unitLevels) p (fun _ => zero_le_one)))
    (hQ.compact.smul r)
  rw [hh] at hi
  change erosionRoot (body p b) + erosionRoot (r • cut p unitLevels) ≤
    erosionRoot (body p b + r • cut p unitLevels) at lo
  rw [hm] at lo
  rw [two_mul]
  exact hi.antisymm lo

end Seven
