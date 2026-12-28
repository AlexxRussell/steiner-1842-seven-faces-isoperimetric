module

public import PrismProofs.Seven.Aggregate
public import PrismProofs.Seven.Volume
public import PrismProofs.Seven.Perturb

@[expose] public section

/-! Global lower bound for the polar volume. -/
open Finset Real
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {v : Triple → Space}
  {T : Finset Triple} {rev : Dart → Dart} {S : Triple}

theorem fan_card (P : SimpleCut p b) (i : Label) :
    (fan p (cells p b) i).card = deg (cells p b) i := by
  unfold deg
  refine card_bij (fun a _ => a.tri) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd,hi⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_darts.mp hd).1,hi ▸ a.i_mem⟩
  · intro a ha a' ha' he
    obtain ⟨hd,hi⟩ := mem_filter.mp ha
    obtain ⟨hd',hi'⟩ := mem_filter.mp ha'
    exact Dart.unique (mem_darts.mp hd).2 (mem_darts.mp hd').2 he (hi.trans hi'.symm)
  · intro t ht
    obtain ⟨hc,hi⟩ := mem_filter.mp ht
    obtain ⟨a,ha,he,hj⟩ := Dart.at_label P hc hi
    exact ⟨a,mem_filter.mpr ⟨ha,hj⟩,he⟩

theorem bill_lower (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) (w d : Label → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) * (2*π) + (∑ i, (deg (cells p b) i : ℝ) * d i) ≤
    ∑ a ∈ darts p (cells p b), bill p v w d a := by
  rw [← sum_fiberwise _ Dart.i, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change _ ≤ ∑ a ∈ fan p (cells p b) i, bill p v w d a
  calc
    _ ≤ w i * (∑ a ∈ fan p (cells p b) i, a.ang p v) + deg (cells p b) i * d i :=
      add_le_add_left (mul_le_mul_of_nonneg_left (fan_sum P hv hr i) (hw i)) _
    _ = ∑ a ∈ fan p (cells p b) i, (w i * a.ang p v + d i) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, fan_card P, nsmul_eq_mul]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      unfold bill
      rw [(mem_filter.mp ha).2]

private theorem weight_sum (f : Bool → ℝ) (S : Triple) :
    (∑ i : Label, f (tag S i)) = (S.card : ℝ) * f true + (7-S.card) * f false := by
  have tab (i : Label) :
      f (tag S i) = (if i ∈ S then f true - f false else 0) + f false := by
    by_cases hi : i ∈ S <;> simp [tag,hi]
  simp_rw [tab]
  rw [sum_add_distrib, sum_ite_mem_eq S (fun _ => f true - f false),
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin]
  push_cast
  ring

private theorem bonus_sum (T : Finset Triple) (S : Triple) :
    (∑ i : Label, (deg T i : ℝ) * bonus (tag S i)) =
    (↑(∑ i ∈ S, deg T i) : ℝ) * (321/1000) := by
  have tab (i : Label) :
      (deg T i : ℝ) * bonus (tag S i) =
      if i ∈ S then (deg T i : ℝ) * (321/1000) else 0 := by
    by_cases hi : i ∈ S <;> simp [tag,bonus,hi]
  simp_rw [tab]
  rw [sum_ite_mem_eq S (fun i => (deg T i : ℝ) * (321/1000)),Nat.cast_sum,sum_mul]

theorem mark_strict (H : LocalBounds) (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) (hc : S.card = 3)
    (hd : 15 ≤ ∑ i ∈ S, deg (cells p b) i) :
    30*tan5 < ∑ a ∈ darts p (cells p b), a.paid p v := by
  have hp : ∀ i, 0 ≤ price (tag S i) := by
    intro i
    unfold price
    split <;> norm_num
  have hb := bill_lower P hv hr _ (fun i => bonus (tag S i)) hp
  rw [weight_sum,bonus_sum,hc] at hb
  have hn := (cells_count P).1
  have ne := card_pos.mp (show 0 < (cells p b).card by omega)
  have hs := sum_lt_sum_of_nonempty ne (fun s hs => mark_cell H P hv hs S)
  unfold markSum markCost paidSum at hs
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hn, sum_cells, sum_cells] at hs
  have h15 : (15:ℝ) ≤ ↑(∑ i ∈ S, deg (cells p b) i) := by exact_mod_cast hd
  norm_num [price] at hb hs h15
  linarith only [hb,hs,h15,Near.t_range.2,pi_gt_d20]

theorem pole_floor (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) (hc : S.card = 2) :
    30*tan5 ≤ ∑ s ∈ cells p b, poleSum p (cells p b) v S s := by
  have hp : ∀ i, 0 ≤ high (tag S i) := by
    intro i
    unfold high priceA priceB
    split <;> linarith [Near.sqrt5_range.2]
  have hb := bill_lower P hv hr _ (fun _ => 0) hp
  rw [weight_sum,hc] at hb
  unfold poleSum poleCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,(cells_count P).1,sum_cells]
  norm_num [high] at hb
  unfold theta high
  push_cast
  linarith only [hb]

def SharpCells (p : Label → Space) (T : Finset Triple) (v : Triple → Space) : Prop :=
  ∃ S : Triple, S.card = 2 ∧ (∀ s ∈ T, (s ∩ S).card = 1) ∧
    ∀ a ∈ darts p T, a.i ∈ S → precise p v a

theorem global_paid (H : LocalBounds) (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) :
    30*tan5 < ∑ a ∈ darts p (cells p b), a.paid p v ∨
    (30*tan5 = ∑ a ∈ darts p (cells p b), a.paid p v) ∧ SharpCells p (cells p b) v := by
  rcases alternatives P with ⟨S,hc,hd⟩|⟨S,hc,hn⟩
  · exact Or.inl (mark_strict H P hv hr hc hd)
  have hcell (s : Triple) (hs : s ∈ cells p b) := pole_cell H P hv hs (hn s hs)
  have hsum := sum_le_sum hcell
  have hlow := pole_floor P hv hr hc
  have htot : (∑ s ∈ cells p b, paidSum p (cells p b) v s) =
      ∑ a ∈ darts p (cells p b), a.paid p v := sum_cells p _ _
  rw [← htot]
  rcases (hlow.trans hsum).lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,S,hc,hn,?_⟩
  intro a ha hi
  have hs := (mem_darts.mp ha).1
  have he := (sum_eq_sum_iff_of_le hcell).mp (hsum.antisymm (h ▸ hlow))
  exact (pole_cell_at H P.toNormal hv ha hi (hn _ hs)).2 (he _ hs)

theorem tangent_volume (H : LocalBounds) (P : Normal p) :
    10*tan5 ≤ vol3 (cut p unitLevels) := by
  obtain ⟨b,hb⟩ := perturb P
  obtain ⟨v,hv⟩ := get_dual hb
  obtain ⟨rev,hr⟩ := get_flip hb
  have hu := volume_lower hb hv hr
  rcases global_paid H hb hv hr with h|⟨h,_⟩ <;> linarith only [hu,h]

end Seven
