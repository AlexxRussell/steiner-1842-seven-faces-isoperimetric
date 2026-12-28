module

public import PrismProofs.Seven.DartFacts
public import PrismProofs.Seven.CornerAlgebra
public import PrismProofs.Seven.Endpoints
public import PrismProofs.Seven.Turning
public import PrismProofs.Seven.Incidence

@[expose] public section

/-! Pair the two views of an edge, then telescope an angle potential
around each original label. No cyclic ordering is assumed. -/

noncomputable section
open Finset Real
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {v : Triple → Space} {a a' : Dart}
  {T : Finset Triple} {rev : Dart → Dart}

theorem get_dual (P : SimpleCut p b) : ∃ v, dual p (cells p b) v := by
  classical
  have h (s : Triple) : ∃ u : Space, s ∈ cells p b → hit p unitLevels s u := by
    by_cases hs : s ∈ cells p b
    · obtain ⟨u,hu⟩ := (mem_cells.mp (P.lift s hs)).2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose v hv using h
  exact ⟨v,hv⟩

theorem edge_unique (P : SimpleCut p b) (ha : a ∈ darts p (cells p b))
    (ha' : a' ∈ darts p (cells p b)) (hi : a.i = a'.i) (hj : a.j = a'.j) : a = a' := by
  obtain ⟨h1,h2⟩ := mem_darts.mp ha
  obtain ⟨h3,h4⟩ := mem_darts.mp ha'
  apply Dart.unique h2 h4 _ hi
  unfold Dart.tri at h1 ⊢
  unfold Dart.pos at h2
  rw [hi,hj] at h1 h2 ⊢
  have he := same_cell_side P h1 h3 (mul_pos h2 h4)
  rw [he]

theorem get_flip (P : SimpleCut p b) : ∃ rev, flipped p (cells p b) rev := by
  classical
  have h (a : Dart) : ∃ d : Dart, a ∈ darts p (cells p b) →
      d ∈ darts p (cells p b) ∧ d.i = a.j ∧ d.j = a.i := by
    by_cases ha : a ∈ darts p (cells p b)
    · obtain ⟨ht,hp⟩ := mem_darts.mp ha
      obtain ⟨l,⟨hl,hs⟩,_⟩ := opposite_cell P ht
      refine ⟨⟨a.j,a.i,l⟩,fun _ => ⟨mem_darts.mpr ⟨?_,?_⟩,rfl,rfl⟩⟩
      · change ({a.j,a.i,l} : Triple) ∈ cells p b
        rwa [insert_comm]
      · change 0 < det (p a.j) (p a.i) (p l)
        rw [det_flip (p a.i) (p a.j) (p l),neg_pos]
        exact neg_of_mul_neg_right hs hp.le
    · exact ⟨a,fun h => (ha h).elim⟩
  choose rev hr using h
  refine ⟨rev,?_⟩
  intro a ha
  obtain ⟨hd,hi,hj⟩ := hr a ha
  obtain ⟨he,hk,hl⟩ := hr (rev a) hd
  exact ⟨hd,hi,hj,edge_unique P he ha (hk.trans hj) (hl.trans hi)⟩

def fan (p : Label → Space) (T : Finset Triple) (i : Label) :=
  (darts p T).filter fun a => a.i = i

theorem fan_nonempty (P : SimpleCut p b) (i : Label) :
    (fan p (cells p b) i).Nonempty := by
  obtain ⟨s,hs,hi⟩ := (cells_count P).2 i
  obtain ⟨a,ha,_,he⟩ := Dart.at_label P hs hi
  exact ⟨a,mem_filter.mpr ⟨ha,he⟩⟩

theorem phase_balance (hr : flipped p T rev) (i : Label) (f : Label → ℝ) :
    ∑ a ∈ fan p T i, f a.k = ∑ a ∈ fan p T i, f a.j := by
  apply sum_nbij' (fun a => rev a.rot.rot) (fun a => (rev a).rot)
  · intro a ha
    obtain ⟨hd,hi⟩ := mem_filter.mp ha
    obtain ⟨he,hj,_⟩ := hr a.rot.rot (Dart.mem_rot (Dart.mem_rot hd))
    exact mem_filter.mpr ⟨he,hj.trans hi⟩
  · intro a ha
    obtain ⟨hd,hi⟩ := mem_filter.mp ha
    obtain ⟨he,_,hj,_⟩ := hr a hd
    exact mem_filter.mpr ⟨Dart.mem_rot he,hj.trans hi⟩
  · intro a ha
    have he := (hr a.rot.rot (Dart.mem_rot (Dart.mem_rot (mem_filter.mp ha).1))).2.2.2
    exact congrArg Dart.rot he
  · intro a ha
    exact (hr a (mem_filter.mp ha).1).2.2.2
  · intro a ha
    have he := (hr a.rot.rot (Dart.mem_rot (Dart.mem_rot (mem_filter.mp ha).1))).2.2.1
    exact congrArg f he.symm

private theorem full_turn (s : Finset Dart) (ne : s.Nonempty) (g f : Dart → ℝ)
    (hz : ∑ a ∈ s, f a = 0)
    (h : ∀ a ∈ s, 0 < g a ∧ (g a = f a ∨ g a = f a + 2*π)) :
    2*π ≤ ∑ a ∈ s, g a := by
  have ha := sum_pos (fun a ha => (h a ha).1) ne
  have hsum : ∑ a ∈ s, (g a - f a) = ∑ a ∈ s, g a := by
    rw [sum_sub_distrib,hz,sub_zero]
  have nn (a : Dart) (ha : a ∈ s) : 0 ≤ g a - f a := by
    rcases (h a ha).2 with he|he <;> linarith [pi_pos]
  have ex : ∃ a ∈ s, g a = f a + 2*π := by
    by_contra! hex
    have he := sum_congr (s₁:=s) (s₂:=s) rfl (fun a h' => (h a h').2.resolve_right (hex a h'))
    exact ha.ne' (he.trans hz)
  obtain ⟨a,ha,he⟩ := ex
  have ht := single_le_sum nn ha
  rw [hsum,he] at ht
  linarith

theorem fan_sum (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hr : flipped p (cells p b) rev) (i : Label) :
    2*π ≤ ∑ a ∈ fan p (cells p b) i, a.ang p v := by
  obtain ⟨f,hf⟩ := exists_phase (p i) (P.unit i)
  apply full_turn _ (fan_nonempty P i) _ (fun a => f (p a.k) - f (p a.j))
  · rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (phase_balance hr i (fun j => f (p j)))
  · intro a ha
    obtain ⟨hd,hi⟩ := mem_filter.mp ha
    subst i
    have hc := Dart.corner P.toNormal hv hd
    exact hf _ _ _ hc (corner_sin hc) (corner_cos hc) (corner_hp hc)

end Seven
