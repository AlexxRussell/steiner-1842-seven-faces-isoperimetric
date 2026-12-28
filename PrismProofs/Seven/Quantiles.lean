module

public import PrismProofs.Seven.Matched

@[expose] public section

/-! The increments of both inverse distribution functions coincide.
Use an extra mesh interval to telescope the midpoint inequalities. -/
open Set
open scoped Pointwise InnerProductSpace
noncomputable section
namespace Seven.Slices

private theorem mesh {L a d : ℝ} (ha : 0 < a) (hd : 0 < d) (n : ℕ)
    (h : a + (n+1:ℝ)*d < L) (f g : ℝ → ℝ)
    (hm : ∀ {x y z}, x ∈ Ioo 0 L → y ∈ Ioo 0 L → z ∈ Ioo 0 L →
      x+z = 2*y → f y + g y ≤ f x + g z) :
    f (a + n*d) - f a ≤ g (a + (n+1:ℝ)*d) - g a ∨ g (a+d) < g a := by
  have stronger : f (a + n*d) - f a ≤ g (a + (n+1:ℝ)*d) - g (a+d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at h ⊢
      have hp : a + (n+1:ℝ)*d < L := by linarith
      have hq : a + n*d < L := by linarith
      have he := hm (x := a + n*d) (y:=a + (n+1:ℝ)*d) (z:=a + (n+1+1:ℝ)*d)
        ⟨by positivity,hq⟩ ⟨by positivity,hp⟩ ⟨by positivity,h⟩ (by ring)
      linarith only [he,ih hp]
  rcases lt_or_ge (g (a+d)) (g a) with ht|ht
  · exact Or.inr ht
  · exact Or.inl (by linarith only [stronger,ht])

variable {A B : Set Space} {u : Space} {a b : ℝ}

theorem increments_le (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B) (he : EqualSum A B)
    (ha' : a ∈ Ioo 0 (erosionRoot A)) (hb' : b ∈ Ioo 0 (erosionRoot A)) (hab : a < b) :
    quantile u A b - quantile u A a ≤ quantile u B b - quantile u B a := by
  by_contra! hn
  let t := quantile u B a + (quantile u A b - quantile u A a)
  have ht : quantile u B b < t := by unfold t; linarith only [hn]
  obtain ⟨r,hr,hrt⟩ := exists_between ht
  have hh : b ∈ Ioo 0 (erosionRoot B) := by rwa [roots_eq he]
  have hf := level hu hB hh
  have hz := rising hB hb (show mass u B (quantile u B b) ∈ Ioo 0 (erosionRoot B) by
    rwa [hf]) hr
  rw [hf] at hz
  have hz' := sub_pos.mpr hz
  have hpos := sub_pos.mpr hab
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b-a)/(mass u B r-b))
  have hp : 0 < (n:ℝ) := (div_pos hpos hz').trans hn'
  let d := (b-a)/n
  have hd : 0 < d := div_pos hpos hp
  have eq : a + (n:ℝ)*d = b := by unfold d; field_simp; ring
  have hu' : d < mass u B r-b := by
    apply (div_lt_iff₀ hp).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hz').mp hn'
  have hu'' : a + (n+1:ℝ)*d < mass u B r := by linarith
  have hL : mass u B r ≤ erosionRoot A := (le_total_mass hB u r).trans_eq (roots_eq he)
  have hlim := hu''.trans_le hL
  have hm := mesh ha'.1 hd n hlim (quantile u A) (quantile u B) (midpoint hu hA hB ha hb he)
  have hlo : a+d ∈ Ioo 0 (erosionRoot B) := by
    rw [roots_eq he]
    have hd' : 0 ≤ (n:ℝ)*d := by positivity
    exact ⟨add_pos ha'.1 hd,by linarith only [hd',hlim]⟩
  have hs : quantile u B a ≤ quantile u B (a+d) :=
    quantile_le hu hB hb (by rwa [roots_eq he]) (by rw [level hu hB hlo]; linarith)
  have hq := hm.resolve_right hs.not_gt
  rw [eq] at hq
  have hen : a + (n+1:ℝ)*d ∈ Ioo 0 (erosionRoot B) := by
    rw [roots_eq he]
    exact ⟨by linarith only [eq,hd,hb'.1],hlim⟩
  have hl := quantile_le hu hB hb hen hu''.le
  unfold t at hrt
  linarith only [hl,hrt,hq]

theorem increments (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B) (he : EqualSum A B)
    (ha' : a ∈ Ioo 0 (erosionRoot A)) (hb' : b ∈ Ioo 0 (erosionRoot A)) :
    quantile u A a - quantile u B a = quantile u A b - quantile u B b := by
  have he' : EqualSum B A := ⟨he.1.symm,by rw [add_comm,he.2,roots_eq he]⟩
  have ha'' : a ∈ Ioo 0 (erosionRoot B) := by rwa [roots_eq he]
  have hb'' : b ∈ Ioo 0 (erosionRoot B) := by rwa [roots_eq he]
  rcases lt_trichotomy a b with h|h|h
  · linarith only [increments_le hu hA hB ha hb he ha' hb' h,
      increments_le hu hB hA hb ha he' ha'' hb'' h]
  · rw [h]
  · linarith only [increments_le hu hA hB ha hb he hb' ha' h,
      increments_le hu hB hA hb ha he' hb'' ha'' h]

theorem translated (hu : ⟪u,u⟫_ℝ = 1) (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B) (he : EqualSum A B) (hp : 0 < vol3 A) :
    ∃ c : ℝ, ∀ t, mass u A t = mass u B (t-c) := by
  have hL := root_pos hp
  let z := erosionRoot A / 2
  have hz : z ∈ Ioo 0 (erosionRoot A) := ⟨half_pos hL,half_lt_self hL⟩
  let c := quantile u A z - quantile u B z
  refine ⟨c,fun t => ?_⟩
  have iff' (x : ℝ) (hx : x ∈ Ioo 0 (erosionRoot A)) :
      x ≤ mass u A t ↔ x ≤ mass u B (t-c) := by
    have hx' : x ∈ Ioo 0 (erosionRoot B) := by rwa [roots_eq he]
    have eq : quantile u A x - quantile u B x = c := increments hu hA hB ha hb he hx hz
    constructor
    · intro h
      have ht := quantile_le hu hA ha hx h
      exact (level hu hB hx').ge.trans (mono hB u (by linarith))
    · intro h
      have ht := quantile_le hu hB hb hx' h
      exact (level hu hA hx).ge.trans (mono hA u (by linarith))
  have na : 0 ≤ mass u A t := erosionRoot_nonneg _
  have nb : 0 ≤ mass u B (t-c) := erosionRoot_nonneg _
  have la := le_total_mass hA u t
  have lb := (le_total_mass hB u (t-c)).trans_eq (roots_eq he)
  rcases lt_trichotomy (mass u A t) (mass u B (t-c)) with h|h|h
  · obtain ⟨x,hx,hx'⟩ := exists_between h
    exact (hx.not_ge ((iff' x ⟨na.trans_lt hx,hx'.trans_le lb⟩).mpr hx'.le)).elim
  · exact h
  · obtain ⟨x,hx,hx'⟩ := exists_between h
    exact (hx.not_ge ((iff' x ⟨nb.trans_lt hx,hx'.trans_le la⟩).mp hx'.le)).elim

end Seven.Slices
