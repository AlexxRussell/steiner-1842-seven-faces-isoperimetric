module

public import PrismProofs.Seven.Belt
public import PrismProofs.Seven.Summed

@[expose] public section

/-! In a sharp cell the other two normals lie on the equator at
azimuths exactly 2π/5 apart. Following a flipped edge gives the next
equatorial normal, and flipping across the equator finds the other pole. -/

open Finset Real
open scoped InnerProductSpace
noncomputable section
namespace Seven
open SweepChoices

structure Step (z e f : Space) : Prop where
  start : Axes z e
  finish : Axes z f
  base : ⟪e,f⟫_ℝ = cos delta
  turn : det z e f = sin delta

variable {z e f u w : Space}

theorem Step.point_eq (h : Step z e f) : f = point z e delta := by
  have he := h.start.decomp f
  rw [← det_last,h.base,h.turn,h.finish.ze,zero_smul,add_zero] at he
  exact he

theorem Step.other (h : Step z e f) (h' : Step u f e) : u = -z := by
  have hd := CornerAlgebra.det_pair z e f u f e
  rw [h.turn,h'.turn,h.start.ze,h.finish.ze,h.start.ee,h.finish.ee,h.base,h'.base] at hd
  have hh : ⟪z,u⟫_ℝ = -1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 sin_delta_pos.ne')
    linear_combination hd + ⟪z,u⟫_ℝ * sin_sq_add_cos_sq delta
  have hr : ⟪u+z,u+z⟫_ℝ = 0 := by
    rw [inner_add_left,inner_add_right,inner_add_right,h'.start.zz,h.start.zz,
      real_inner_comm z u,hh]
    norm_num
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hr)

private theorem orthogonal {p q r v : Space} (h : Corner p q r v)
    (hh : hs v = 1+tan5^2) (hx : ratio p q v = tan5) : ⟪p,q⟫_ℝ = 0 := by
  have hd := corner_dsq h
  rw [hh,hx] at hd
  have h1 : dsq p q = 1 :=
    mul_right_cancel₀ (show 1+tan5^2 ≠ 0 by positivity) (by rw [one_mul]; exact hd.symm)
  rw [dsq,div_eq_iff (corner_base h).ne'] at h1
  linarith

theorem step_of_corner (h : Corner z e f w) (h' : Corner f z e w)
    (hp : prismEq (ratio e f w) (ratio f z w) (ratio z e w)) : Step z e f := by
  obtain ⟨hx,hy,hz⟩ := hp
  have he := corner_sum h
  have ht : 1/tan5*tan5 = 1 := div_mul_cancel₀ _ Near.t_pos.ne'
  rw [hx,hy,hz,mul_comm tan5 (1/tan5),ht] at he
  have hh : hs w = 1+tan5^2 := by linarith
  have hze := orthogonal h hh hz
  have hzf : ⟪z,f⟫_ℝ = 0 := by rw [real_inner_comm]; exact orthogonal h' hh hy
  refine ⟨⟨h.pp,h.qq,hze⟩,⟨h.pp,h.rr,hzf⟩,?_,?_⟩
  · have hc := corner_cos h
    rw [hh,hze,hzf,hz,hy] at hc
    apply mul_left_cancel₀ (show 1+tan5^2 ≠ 0 by positivity)
    linarith only [hc,delta_pair.1]
  · have hc := corner_sin h
    rw [hh,hze,hzf,hz,hy] at hc
    apply mul_left_cancel₀ (show 1+tan5^2 ≠ 0 by positivity)
    linarith only [hc,delta_pair.2]

variable {p : Label → Space} {b : Label → ℝ} {v : Triple → Space}
  {T : Finset Triple} {rev : Dart → Dart} {a : Dart} {S : Triple}

theorem Dart.step (P : Normal p) (hv : dual p T v) (ha : a ∈ darts p T)
    (he : precise p v a) : Step (p a.i) (p a.j) (p a.k) := by
  have hb := Dart.corner P hv (Dart.mem_rot (Dart.mem_rot ha))
  simp only [precise,prismEq,Dart.ray,Dart.rot_tri] at he
  simp only [Dart.rot_tri] at hb
  exact step_of_corner (Dart.corner P hv ha) hb he

theorem rotation_walk (hr : flipped p T rev)
    (h : ∀ d ∈ darts p T, d.i ∈ S → Step (p d.i) (p d.j) (p d.k))
    (ha : a ∈ darts p T) (hi : a.i ∈ S) (n : ℕ) :
    ∃ d ∈ darts p T, d.i = a.i ∧ p d.j = point (p a.i) (p a.j) (n*delta) := by
  induction n with
  | zero => exact ⟨a,ha,rfl,by simp [point_zero]⟩
  | succ n ih =>
    obtain ⟨d,hd,hdi,hdj⟩ := ih
    obtain ⟨hf,hfi,hfj,_⟩ := hr _ (Dart.mem_rot (Dart.mem_rot hd))
    refine ⟨rev d.rot.rot,hf,hfi.trans hdi,?_⟩
    have hh := (h d hd (hdi.symm ▸ hi)).point_eq
    rw [hdi,hdj,(h a ha hi).start.add_angle] at hh
    rw [hfj,Nat.cast_succ,add_mul,one_mul]
    exact hh

theorem other_pole (hr : flipped p T rev)
    (h : ∀ d ∈ darts p T, d.i ∈ S → Step (p d.i) (p d.j) (p d.k))
    (hn : ∀ s ∈ T, (s ∩ S).card = 1) (ha : a ∈ darts p T) (hi : a.i ∈ S) :
    -(p a.i) ∈ Set.range p := by
  have hu := card_eq_one_iff_existsUnique.mp (hn _ (mem_darts.mp ha).1)
  have uniq {i : Label} (hm : i ∈ a.tri) (he : i ∈ S) : a.i = i :=
    hu.unique (mem_inter.mpr ⟨a.i_mem,hi⟩) (mem_inter.mpr ⟨hm,he⟩)
  have hd := Dart.distinct (mem_darts.mp ha).2
  obtain ⟨hf,hfi,hfj,_⟩ := hr _ (Dart.mem_rot ha)
  let d := rev a.rot
  have di : d.i = a.k := hfi
  have dj : d.j = a.j := hfj
  have dk : d.k ∈ S := by
    obtain ⟨q,hq,_⟩ := card_eq_one_iff_existsUnique.mp (hn _ (mem_darts.mp hf).1)
    obtain ⟨hm,hS⟩ := mem_inter.mp hq
    change q ∈ d.tri at hm
    simp only [Dart.tri,di,dj,mem_insert,mem_singleton] at hm
    rcases hm with hq|hq|hq
    · exact (hd.2.1 (uniq a.k_mem (hq ▸ hS))).elim
    · exact (hd.1 (uniq a.j_mem (hq ▸ hS))).elim
    · exact hq ▸ hS
  have hs : Step (p d.k) (p d.i) (p d.j) :=
    h _ (Dart.mem_rot (Dart.mem_rot hf)) dk
  rw [di,dj] at hs
  exact ⟨d.k,(h _ ha hi).other hs⟩

theorem from_sharp (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) (hh : SharpCells p (cells p b) v) : Regular p := by
  classical
  obtain ⟨S,hc,hn,hp⟩ := hh
  have h (d : Dart) (hd : d ∈ darts p (cells p b)) (hi : d.i ∈ S) :=
    Dart.step P.toNormal hv hd (hp d hd hi)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,ha⟩ := fan_nonempty P i
  obtain ⟨hd,he⟩ := mem_filter.mp ha
  subst i
  have hax := (h _ hd hi).start
  refine ⟨p a.i,p a.j,hax,?_⟩
  have hsub : prismNormals (p a.i) (p a.j) ⊆ univ.image p := by
    intro x hx
    rw [mem_image]
    rcases mem_prismNormals.mp hx with h₁|h₂|h₃
    · exact ⟨a.i,mem_univ _,h₁.symm⟩
    · obtain ⟨k,hk⟩ := other_pole hr h hn hd hi
      exact ⟨k,mem_univ _,hk.trans h₂.symm⟩
    · obtain ⟨n,_,hen⟩ := mem_belt.mp h₃
      obtain ⟨d,_,_,hj⟩ := rotation_walk hr h hd hi n
      exact ⟨d.j,mem_univ _,hj.trans hen⟩
  have hh := eq_of_subset_of_card_le hsub (by
    rw [hax.prism_card]
    exact card_image_le.trans (by simp [Label]))
  rw [hh,coe_image,coe_univ,Set.image_univ]

theorem regular_of_min (H : LocalBounds) (P : Normal p)
    (hv : vol3 (cut p unitLevels) = 10*tan5) : Regular p := by
  obtain ⟨b,hb⟩ := perturb P
  obtain ⟨v,hv'⟩ := get_dual hb
  obtain ⟨rev,hr⟩ := get_flip hb
  have hu := volume_lower hb hv' hr
  rcases global_paid H hb hv' hr with h|⟨_,h⟩
  · linarith only [hu,h,hv]
  · exact from_sharp hb hv' hr h

end Seven
