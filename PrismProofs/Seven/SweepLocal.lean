module

public import PrismProofs.Seven.Extremes
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-! Local signs at a simple vertex characterize the global height extremum on a face. -/

open scoped InnerProductSpace Matrix Topology
open Finset Filter
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {c : Space}
  {s t : Triple} {d : Bool} {v w : Space}

namespace SweepLocal

private lemma det_dot (a q r : Space) :
    det a q r = a.ofLp ⬝ᵥ q.ofLp ⨯₃ r.ofLp :=
  (triple_product_eq_det _ _ _).symm

private lemma cycle (a q r : Space) : det a q r = det q r a := by
  rw [det_dot, det_dot, triple_product_permutation]

private lemma swap (a q r : Space) : det q a r = -det a q r := by
  rw [← cycle r q a, ← cycle r a q, det_dot, det_dot, ← cross_anticomm, dotProduct_neg]

/-- Expand the same double cross product in the two possible ways. -/
private lemma cramer (a q r c x : Space) :
    det a q r * ⟪c,x⟫_ℝ =
      det q r c * ⟪a,x⟫_ℝ + det r a c * ⟪q,x⟫_ℝ + det a q c * ⟪r,x⟫_ℝ := by
  have h := (cross_cross_eq_smul_sub_smul a.ofLp q.ofLp (r.ofLp ⨯₃ c.ofLp)).symm.trans
    (cross_cross_eq_smul_sub_smul' (a.ofLp ⨯₃ q.ofLp) r.ofLp c.ofLp)
  rw [dotProduct_comm (a.ofLp ⨯₃ q.ofLp) c.ofLp] at h
  have hx := congrArg (fun y => x.ofLp ⬝ᵥ y) h
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← det_dot] at hx
  rw [swap r a c, cycle c a q, cycle r a q] at hx
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  linarith only [hx]

/-- Use the same signed height inequality in both sweep directions. -/
private def orient (d : Bool) : ℝ := if d then -1 else 1

private lemma compare_iff :
    (if d then ⟪c,v⟫_ℝ ≤ ⟪c,w⟫_ℝ else ⟪c,w⟫_ℝ ≤ ⟪c,v⟫_ℝ) ↔
      orient d * ⟪c,w - v⟫_ℝ ≤ 0 := by
  rw [inner_sub_right]
  cases d
  · rw [ite_eq_right Bool.false_ne_true, show orient false = 1 from rfl, one_mul, sub_nonpos]
  · rw [ite_eq_left rfl, show orient true = -1 from rfl, neg_one_mul, neg_nonpos, sub_nonneg]

private lemma erase_pair {i j k : Label} (h : t.card = 3) (e : t = {i,j,k}) :
    t.erase i = {j,k} := by
  rw [e] at h ⊢
  apply erase_insert
  intro hi
  rw [card_insert_of_mem hi] at h
  have hle : ({j,k} : Triple).card ≤ 2 := card_le_two
  omega

/-- The other two labels in the existential test can occur in either order. -/
private lemma direction_true {i j k : Label} (h : t.card = 3) (e : t = {i,j,k}) :
    directions p c t i = true ↔ det (p j) (p k) c * det (p i) (p j) (p k) < 0 := by
  classical
  rw [directions, decide_eq_true_eq, cycle (p i) (p j) (p k)]
  constructor
  · rintro ⟨u, z, e', hneg⟩
    have hp := (erase_pair h e').symm.trans (erase_pair h e)
    have hs : ({u,z} : Set Label) = {j,k} := by
      simpa using congrArg (fun f : Triple => (f : Set Label)) hp
    rcases Set.pair_eq_pair_iff.mp hs with ⟨hu, hz⟩ | ⟨hu, hz⟩ <;> subst u <;> subst z
    · exact hneg
    · rw [swap (p j) (p k) c, swap (p j) (p k) (p i), neg_mul_neg] at hneg
      exact hneg
  · exact fun hneg => ⟨j,k,e,hneg⟩

private lemma direction_iff (P : SimpleCut p b) (hc : goodDir p b c)
    {i j k : Label} (ht : t ∈ cells p b) (e : t = {i,j,k}) :
    directions p c t i = d ↔
      0 ≤ orient d * (det (p j) (p k) c * det (p i) (p j) (p k)) := by
  have ht' : ({i,j,k} : Triple) ∈ cells p b := e ▸ ht
  have hn := mul_ne_zero (hc.1 i j k ht') (P.regular i j k ht')
  have h := direction_true (p := p) (c := c) (mem_cells.mp ht).1 e
  cases d
  · rw [Bool.eq_false_iff, ne_eq, h, not_lt]
    simp [orient]
  · rw [h]
    simpa [orient] using (lt_iff_le_and_ne.trans (and_iff_left hn))

/-- A ray respecting the active cuts stays feasible for a small positive time. -/
private lemma small_step (P : SimpleCut p b) (ht : t ∈ cells p b) (hv : hit p b t v)
    (hst : s ⊆ t) (u : Space) (hin : ∀ l ∈ t, ⟪p l,u⟫_ℝ ≤ 0)
    (hfix : ∀ l ∈ s, ⟪p l,u⟫_ℝ = 0) :
    ∃ r : ℝ, 0 < r ∧ hit p b s (v + r • u) := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hcut : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ l, ⟪p l,v + r • u⟫_ℝ ≤ b l := by
    rw [eventually_all]
    intro l
    by_cases hl : l ∈ t
    · refine hpos.mono fun r hr => ?_
      rw [inner_add_right, real_inner_smul_right, hv.2 l hl]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le (hin l hl))
    · have hlt : ⟪p l,v⟫_ℝ < b l :=
        lt_of_le_of_ne (hv.1 l) fun he => hl (P.exactThree t v (mem_cells.mp ht).1 hv l he)
      have hf : ContinuousAt (fun r : ℝ => ⟪p l,v + r • u⟫_ℝ) 0 := by fun_prop
      have hnear : ∀ᶠ r : ℝ in 𝓝 0, ⟪p l,v + r • u⟫_ℝ < b l :=
        hf.eventually_lt continuousAt_const (by simpa using hlt)
      exact (hnear.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨r, hr, hfeas⟩ := (hpos.and hcut).exists
  refine ⟨r, hr, hfeas, fun l hl => ?_⟩
  rw [inner_add_right, real_inner_smul_right, hfix l hl, mul_zero, add_zero, hv.2 l (hst hl)]

private lemma necessary (P : SimpleCut p b) (hc : goodDir p b c)
    (ht : t ∈ cells p b) (hv : hit p b t v) (hst : s ⊆ t) (hm : maxOn p b c s d v)
    (i : Label) (hi : i ∈ t) (his : i ∉ s) : directions p c t i = d := by
  have hcard : (t.erase i).card = 2 := by
    rw [card_erase_of_mem hi, (mem_cells.mp ht).1]
  obtain ⟨j,k,_,hjk⟩ := card_eq_two.mp hcard
  have e : t = {i,j,k} := by rw [← hjk, insert_erase hi]
  apply (direction_iff P hc ht e).mpr
  let D := det (p i) (p j) (p k)
  let u : Space := (-D) • WithLp.toLp 2 ((p j).ofLp ⨯₃ (p k).ofLp)
  have hu (z : Space) : ⟪z,u⟫_ℝ = -D * det z (p j) (p k) := by
    unfold u
    rw [real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp, det_dot]
  have hzero (l : Label) (hl : l ∈ t) (hne : l ≠ i) : ⟪p l,u⟫_ℝ = 0 := by
    have hl' := mem_erase.mpr ⟨hne,hl⟩
    rw [hjk, mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · rw [hu, det_dot, dot_self_cross, mul_zero]
    · rw [hu, det_dot, dot_cross_self, mul_zero]
  have hin (l : Label) (hl : l ∈ t) : ⟪p l,u⟫_ℝ ≤ 0 := by
    by_cases h : l = i
    · rw [h, hu, neg_mul, neg_nonpos]
      exact mul_self_nonneg D
    · exact (hzero l hl h).le
  obtain ⟨r,hr,hw⟩ := small_step P ht hv hst u hin
    (fun l hl => hzero l (hst hl) (fun he => his (he ▸ hl)))
  have he := compare_iff.mp (hm.2 _ hw)
  rw [add_sub_cancel_left, real_inner_smul_right, hu, cycle c (p j) (p k)] at he
  apply neg_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hr
  calc
    _ = orient d * (r * (-D * det (p j) (p k) c)) := by unfold D; ring
    _ ≤ 0 := he

/-- A fixed cut contributes zero. On a free cut the direction test gives the sign.
In either case genericity lets us recover tightness from a zero contribution. -/
private lemma term_bound (P : SimpleCut p b) (hc : goodDir p b c)
    (ht : t ∈ cells p b) (hv : hit p b t v) (hw : hit p b s w)
    (hsign : ∀ i ∈ t, i ∉ s → directions p c t i = d)
    {i j k : Label} (e : t = {i,j,k}) :
    let a := orient d * (det (p j) (p k) c * det (p i) (p j) (p k))
    let x := ⟪p i,w-v⟫_ℝ
    a * x ≤ 0 ∧ (a * x = 0 → x = 0) := by
  have hi : i ∈ t := by rw [e]; exact mem_insert_self _ _
  dsimp only
  by_cases his : i ∈ s
  · simp [inner_sub_right, hw.2 i his, hv.2 i hi]
  have ht' : ({i,j,k} : Triple) ∈ cells p b := e ▸ ht
  have ha := (direction_iff P hc ht e).mp (hsign i hi his)
  have hne : orient d ≠ 0 := by cases d <;> simp [orient]
  have hcoef := mul_ne_zero hne (mul_ne_zero (hc.1 i j k ht') (P.regular i j k ht'))
  refine ⟨mul_nonpos_of_nonneg_of_nonpos ha ?_, fun he => (mul_eq_zero.mp he).resolve_left hcoef⟩
  rw [inner_sub_right, hv.2 i hi]
  exact sub_nonpos.mpr (hw.1 i)

/-- Multiply Cramer's formula by the signed determinant so its left coefficient
is a positive square, regardless of the ordering of the three labels. -/
private lemma combine {D E a b f x y z u : ℝ}
    (hD : D ≠ 0) (he : D * u = a*x + b*y + f*z)
    (hx : E * (a*D) * x ≤ 0 ∧ (E * (a*D) * x = 0 → x = 0))
    (hy : E * (b*D) * y ≤ 0 ∧ (E * (b*D) * y = 0 → y = 0))
    (hz : E * (f*D) * z ≤ 0 ∧ (E * (f*D) * z = 0 → z = 0)) :
    E * u ≤ 0 ∧ (0 ≤ E * u → x = 0 ∧ y = 0 ∧ z = 0) := by
  have hsum : D^2 * (E*u) = E*(a*D)*x + E*(b*D)*y + E*(f*D)*z := by
    calc
      _ = E * D * (D*u) := by ring
      _ = _ := by rw [he]; ring
  have hpos := sq_pos_of_ne_zero hD
  refine ⟨nonpos_of_mul_nonpos_right (hsum.trans_le (add_nonpos (add_nonpos hx.1 hy.1) hz.1))
    hpos, ?_⟩
  intro h
  have hrev := mul_nonneg hpos.le h
  rw [hsum] at hrev
  refine ⟨hx.2 ?_, hy.2 ?_, hz.2 ?_⟩ <;> linarith only [hx.1, hy.1, hz.1, hrev]

private lemma sufficient (P : SimpleCut p b) (hc : goodDir p b c)
    (ht : t ∈ cells p b) (hv : hit p b t v)
    (hsign : ∀ i ∈ t, i ∉ s → directions p c t i = d) (hw : hit p b s w) :
    orient d * ⟪c,w-v⟫_ℝ ≤ 0 ∧ (0 ≤ orient d * ⟪c,w-v⟫_ℝ → v = w) := by
  obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp (mem_cells.mp ht).1
  have ej : t = {j,k,i} := by rw [e, insert_comm, Finset.pair_comm i k]
  have ek : t = {k,i,j} := by rw [ej, insert_comm, Finset.pair_comm j i]
  have hi := term_bound P hc ht hv hw hsign e
  have hj := term_bound P hc ht hv hw hsign ej
  have hk := term_bound P hc ht hv hw hsign ek
  rw [← cycle (p i) (p j) (p k)] at hj
  rw [cycle (p k) (p i) (p j)] at hk
  have hD := P.regular i j k (e ▸ ht)
  have h := combine hD (cramer (p i) (p j) (p k) c (w-v)) hi hj hk
  refine ⟨h.1, fun hrev => ?_⟩
  obtain ⟨hx,hy,hz⟩ := h.2 hrev
  have hself := cramer (p i) (p j) (p k) (w-v) (w-v)
  rw [hx, hy, hz, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hself
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hself).resolve_left hD))).symm

end SweepLocal

theorem sweep_iff (P : SimpleCut p b) (hc : goodDir p b c)
    (ht : t ∈ cells p b) (hv : hit p b t v) (hst : s ⊆ t) :
    maxOn p b c s d v ↔ t ∈ extremes (cells p b) (directions p c) s d := by
  classical
  rw [extremes, mem_filter]
  constructor
  · exact fun hm => ⟨ht, hst, SweepLocal.necessary P hc ht hv hst hm⟩
  · rintro ⟨_, _, hsign⟩
    refine ⟨⟨hv.1, fun i hi => hv.2 i (hst hi)⟩, fun w hw => ?_⟩
    exact SweepLocal.compare_iff.mpr (SweepLocal.sufficient P hc ht hv hsign hw).1

theorem sweep_unique (P : SimpleCut p b) (hc : goodDir p b c)
    (ht : t ∈ cells p b) (hv : hit p b t v) (hst : s ⊆ t)
    (hm : maxOn p b c s d v) {w : Space} (hw : maxOn p b c s d w) : v = w := by
  have hsign := SweepLocal.necessary P hc ht hv hst hm
  apply (SweepLocal.sufficient P hc ht hv hsign hw.1).2
  have h := SweepLocal.compare_iff.mp (hw.2 v hm.1)
  rw [← neg_sub w v, inner_neg_right, mul_neg, neg_nonpos] at h
  exact h

end Seven
