module

public import PrismProofs.Seven.Edge
public import PrismProofs.Seven.TetraVolume

@[expose] public section

/-! Each nondegenerate tetrahedron determines its first normal uniquely.
A second, normalized gap then determines its edge uniquely. -/

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Seven

variable {p : Label → Space} {i j : Label} {v w u : Space}

def piece (a b c : Space) : Set Space := by
  classical
  exact if det a b c = 0 then ∅ else openTet a b c

theorem piece_measurable (a b c : Space) : MeasurableSet (piece a b c) := by
  unfold piece
  split
  · exact MeasurableSet.empty
  · exact measurableSet_openTet _ _ _

theorem piece_volume (a b c : Space) : 6 * volume.real (piece a b c) = |det a b c| := by
  unfold piece
  split
  · rename_i h
    rw [h]
    simp
  · rw [measureReal_def,volume_openTet]
    unfold det
    ring

structure Ridge (p : Label → Space) (i j : Label) (v w : Space) : Prop where
  ne : i ≠ j
  first : v ∈ cut p unitLevels
  second : w ∈ cut p unitLevels
  iv : ⟪p i,v⟫_ℝ = 1
  iw : ⟪p i,w⟫_ℝ = 1
  jv : ⟪p j,v⟫_ℝ = 1
  jw : ⟪p j,w⟫_ℝ = 1

def gap (p : Label → Space) (i : Label) (x : Space) (k : Label) :=
  (⟪p i,x⟫_ℝ - ⟪p k,x⟫_ℝ) / (1-⟪p k,p i⟫_ℝ)

structure Owner (p : Label → Space) (u : Space) (i j : Label) : Prop where
  ne : i ≠ j
  top : ∀ k : Label, k ≠ i → ⟪p k,u⟫_ℝ < ⟪p i,u⟫_ℝ
  next : ∀ k : Label, k ≠ i → k ≠ j → gap p i u j < gap p i u k

theorem Owner.unique {r s : Label} (h : Owner p u i j) (h' : Owner p u r s) :
    i = r ∧ j = s := by
  have hir : i = r := by
    by_contra hc
    exact (h'.top i hc).not_ge (h.top r (Ne.symm hc)).le
  subst r
  refine ⟨rfl,?_⟩
  by_contra hc
  exact (h.next s h'.ne.symm (Ne.symm hc)).not_ge (h'.next j h.ne.symm hc).le

theorem Ridge.owner (P : Normal p) (h : Ridge p i j v w)
    (hu : u ∈ piece (p i) v w) : u ∈ cut p unitLevels ∧ Owner p u i j := by
  unfold piece at hu
  split at hu
  · contradiction
  rename_i hn
  obtain ⟨a,b,c,ha,hb,hc,hs,he⟩ := hu
  have ip (k : Label) : ⟪p k,u⟫_ℝ =
      a*⟪p k,p i⟫_ℝ+b*⟪p k,v⟫_ℝ+c*⟪p k,w⟫_ℝ := by
    rw [he,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right]
  have hu' : ⟪p i,u⟫_ℝ = a+b+c := by rw [ip i,P.unit,h.iv,h.iw]; ring
  have hj' : ⟪p j,u⟫_ℝ = a*⟪p j,p i⟫_ℝ+b+c := by rw [ip j,h.jv,h.jw]; ring
  have kv (k : Label) : ⟪p k,v⟫_ℝ ≤ 1 := h.first k
  have kw (k : Label) : ⟪p k,w⟫_ℝ ≤ 1 := h.second k
  have top (k : Label) (hk : k ≠ i) : ⟪p k,u⟫_ℝ < ⟪p i,u⟫_ℝ := by
    rw [hu',ip k]
    linarith only [mul_lt_mul_of_pos_left (P.sep k i hk) ha,
      mul_le_mul_of_nonneg_left (kv k) hb.le,mul_le_mul_of_nonneg_left (kw k) hc.le]
  refine ⟨?_,h.ne,top,?_⟩
  · intro k
    change ⟪p k,u⟫_ℝ ≤ 1
    by_cases hi : k = i
    · rw [hi,hu']
      exact hs.le
    · exact (top k hi).le.trans (hu'.trans_le hs.le)
  · intro k hki hkj
    have hx : ⟪p k,v⟫_ℝ < 1 ∨ ⟪p k,w⟫_ℝ < 1 := by
      rcases (kv k).lt_or_eq with hkv|hkv
      · exact Or.inl hkv
      rcases (kw k).lt_or_eq with hkw|hkw
      · exact Or.inr hkw
      exact (hn (only_two_normals (P.unit i) (P.unit j) (P.unit k) (P.sep i j h.ne)
        (P.sep i k hki.symm) (P.sep j k hkj.symm) h.iv h.iw h.jv h.jw hkv hkw)).elim
    have hg : gap p i u j = a := by
      unfold gap
      rw [hu',hj',div_eq_iff (sub_pos.mpr (P.sep j i h.ne.symm)).ne']
      ring
    rw [hg]
    unfold gap
    rw [hu',ip k,lt_div_iff₀ (sub_pos.mpr (P.sep k i hki))]
    rcases hx with hkv | hkw
    · linarith only [mul_lt_mul_of_pos_left hkv hb,mul_le_mul_of_nonneg_left (kw k) hc.le]
    · linarith only [mul_lt_mul_of_pos_left hkw hc,mul_le_mul_of_nonneg_left (kv k) hb.le]

end Seven
