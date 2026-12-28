module

public import PrismProofs.Seven.Near.Quadratic
public import PrismProofs.Seven.Cert.Meaning
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The remaining six boxes on the sharp row. -/
open Real Set Seven.Cert
noncomputable section
namespace Seven.Near

variable {H x y z : ℝ}

private theorem chart_bounds {u a b : ℝ} (h : 0 < 1+u)
    (ha : 0 < a) (hb : 0 < b) (hl : a/1000000 ≤ 1/(1+u)) (hu : 1/(1+u) ≤ b/1000000) :
    1000000/b - 1 ≤ u ∧ u ≤ 1000000/a - 1 := by
  rw [le_div_iff₀ h] at hl
  rw [div_le_iff₀ h] at hu
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hb]
    linarith
  · rw [le_sub_iff_add_le,le_div_iff₀ ha]
    linarith

private theorem inX (h : 0 < x)
    (hl : 420798/1000000 ≤ 1/(1+x)) (hu : 1/(1+x) ≤ 420817/1000000) :
    x ∈ Icc (13762/10000) (13766/10000) ∧ |x-q| ≤ 1/10000 := by
  have hb := chart_bounds (by linarith : 0 < 1+x) (by norm_num) (by norm_num) hl hu
  rw [abs_le]
  exact ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,
    by linarith [hb.1,q_range.2],by linarith [hb.2,q_range.1]⟩

private theorem inY
    (hl : 579183/1000000 ≤ 1/(1+y)) (hu : 1/(1+y) ≤ 579202/1000000) :
    y ∈ Icc (7264/10000) (7267/10000) ∧ |y-tan5| ≤ 1/10000 := by
  have hy : 0 < 1+y := (div_pos_iff_of_pos_left zero_lt_one).mp (by linarith : 0 < 1/(1+y))
  have hb := chart_bounds hy (by norm_num) (by norm_num) hl hu
  rw [abs_le]
  exact ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,
    by linarith [hb.1,t_range.2],by linarith [hb.2,t_range.1]⟩

private theorem q_local : q ∈ Icc (13762/10000) (13766/10000) :=
  ⟨by linarith [q_range.1],by linarith [q_range.2]⟩

private theorem t_local : tan5 ∈ Icc (7264/10000) (7267/10000) :=
  ⟨by linarith [t_range.1],by linarith [t_range.2]⟩

private theorem Hbound (o : Ordered H x y z) (hx : x ∈ Icc (13762/10000) (13766/10000))
    (hy : y ∈ Icc (7264/10000) (7267/10000)) (hz : z ∈ Icc (7264/10000) (7267/10000)) :
    H ≤ 1529/1000 := by
  have hx' : 0 < x := by linarith [hx.1]
  have hy' : 0 < y := by linarith [hy.1]
  have hz' : 0 < z := by linarith [hz.1]
  calc
    _ = _ := o.form
    _ ≤ (13766/10000)*(7267/10000)+(7267/10000)*(7267/10000)+
        (7267/10000)*(13766/10000)-1 := by
      have ex := hx.2
      have ey := hy.2
      have ez := hz.2
      gcongr
    _ ≤ _ := by norm_num

private theorem x_free (hp : 0 < H) (he : H ≤ 1529/1000) (hx : x ∈ Icc (13762/10000) (13766/10000)) :
    H*(g q+d*(x-q)) - (2*priceB)*(arctan q+(x-q)/J q) + (79/100)*(x-q)^2 ≤
    charge H x - (2*priceB)*arctan x := by
  apply bandX.scalar q_local hx hp he
  · unfold priceB; linarith [sqrt5_range.2]
  · unfold priceB; linarith [sqrt5_range.2]

private theorem y_free (hp : 0 < H) (he : H ≤ 1529/1000) (hy : y ∈ Icc (7264/10000) (7267/10000)) :
    H*(g tan5+e*(y-tan5)) - (priceA+priceB)*(arctan tan5+(y-tan5)/J tan5)
      + (79/100)*(y-tan5)^2 ≤ charge H y - (priceA+priceB)*arctan y := by
  apply bandY.scalar t_local hy hp he
  · unfold priceA priceB; linarith [sqrt5_range.2]
  · unfold priceA priceB; linarith [sqrt5_range.2]

private theorem expansion (o : Ordered H x y z) :
    H = J tan5+U (x-q) (y-tan5) (z-tan5)+V (x-q) (y-tan5) (z-tan5) := by
  have hq : q*tan5 = 1 := div_mul_cancel₀ _ t_pos.ne'
  rw [o.form]
  unfold J U V
  linear_combination 2 * hq

private theorem linear_cancel (o : Ordered H x y z) :
    H*(L+R (x-q) (y-tan5) (z-tan5)) - poleRow q tan5 tan5 -
    (2*priceB)*((x-q)/J q) -
    (priceA+priceB)*((y-tan5)/J tan5+(z-tan5)/J tan5) =
    U (x-q) (y-tan5) (z-tan5)*R (x-q) (y-tan5) (z-tan5) +
    (L+R (x-q) (y-tan5) (z-tan5))*V (x-q) (y-tan5) (z-tan5) := by
  rw [expansion o, ← base_value]
  unfold U R
  linear_combination (x-q) * stationary_x + (y-tan5+ (z-tan5)) * stationary_y

private theorem sharp_away (o : Ordered H x y z)
    (hx : x ∈ Icc (13762/10000) (13766/10000)) (hy : y ∈ Icc (7264/10000) (7267/10000))
    (hz : z ∈ Icc (7264/10000) (7267/10000))
    (ex : |x-q| ≤ 1/10000) (ey : |y-tan5| ≤ 1/10000) (ez : |z-tan5| ≤ 1/10000)
    (hn : 0 < N (x-q) (y-tan5) (z-tan5)) : poleRow x y z < total H x y z := by
  have hh := Hbound o hx hy hz
  have c := linear_cancel o
  have p := remainder ex ey ez hn
  have l : H*(g q+g tan5+g tan5) = H*L := by rw [base_g]
  unfold total
  unfold poleRow at c ⊢
  unfold R at c
  unfold N R at p
  linarith only [c,p,l,x_free o.pos hh hx,y_free o.pos hh hy,y_free o.pos hh hz]

private theorem sharp_at (o : Ordered H q tan5 tan5) :
    poleRow q tan5 tan5 = total H q tan5 tan5 := by
  have hb := Hbound o q_local t_local t_local
  have he : H = J tan5 := by simpa [U,V] using expansion o
  unfold total
  rw [bandX.uncapped q_local o.pos hb,bandY.uncapped t_local o.pos hb,← mul_add,← mul_add,
    base_g,he,base_value]

theorem local_bound : RealLocal := by
  intro H x y z o h
  obtain ⟨a,b,c,e',f,j⟩ := h
  have hxp : 0 < x := by linarith [o.zy,o.sum,o.yx]
  obtain ⟨hx,ex⟩ := inX hxp a b
  obtain ⟨hy,ey⟩ := inY c e'
  obtain ⟨hz,ez⟩ := inY f j
  by_cases hn : 0 < N (x-q) (y-tan5) (z-tan5)
  · exact Or.inl (sharp_away o hx hy hz ex ey ez hn)
  unfold N at hn
  have hx0 : x = q := by nlinarith [sq_nonneg (y-tan5),sq_nonneg (z-tan5)]
  have hy0 : y = tan5 := by nlinarith [sq_nonneg (x-q),sq_nonneg (z-tan5)]
  have hz0 : z = tan5 := by nlinarith [sq_nonneg (x-q),sq_nonneg (y-tan5)]
  subst x y z
  exact Or.inr ⟨rfl,sharp_at o,rfl,rfl,rfl⟩

end Seven.Near
