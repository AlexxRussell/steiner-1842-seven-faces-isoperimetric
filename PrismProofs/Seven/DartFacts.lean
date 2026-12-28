module

public import PrismProofs.Seven.Darts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The three views of an oriented triangle. -/
open Finset
open scoped InnerProductSpace
noncomputable section
namespace Seven

variable {p : Label → Space} {T : Finset Triple} {b : Label → ℝ} {a a' : Dart}
  {s : Triple} {v : Triple → Space}

private theorem det_coords (p q r : Space) :
    det p q r = p 0*q 1*r 2-p 0*q 2*r 1-p 1*q 0*r 2+p 1*q 2*r 0
      + p 2*q 0*r 1-p 2*q 1*r 0 :=
  Matrix.det_fin_three ![p.ofLp, q.ofLp, r.ofLp]

theorem det_cyc (x y z : Space) : det y z x = det x y z := by
  rw [det_coords,det_coords]
  ring

theorem det_flip (x y z : Space) : det y x z = -det x y z := by
  rw [det_coords,det_coords]
  ring

theorem det_flip_right (x y z : Space) : det x z y = -det x y z := by
  calc
    _ = det z y x := (det_cyc x z y).symm
    _ = -det y z x := det_flip y z x
    _ = _ := by rw [det_cyc x y z]

theorem Dart.distinct (h : a.pos p) : a.i ≠ a.j ∧ a.i ≠ a.k ∧ a.j ≠ a.k := by
  unfold Dart.pos at h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he] at h
    linarith [det_flip (p a.j) (p a.j) (p a.k)]
  · intro he
    rw [he] at h
    have hh := det_cyc (p a.k) (p a.j) (p a.k)
    linarith [det_flip_right (p a.j) (p a.k) (p a.k)]
  · intro he
    rw [he] at h
    linarith [det_flip_right (p a.i) (p a.k) (p a.k)]

@[simp] theorem Dart.rot_tri (a : Dart) : a.rot.tri = a.tri := by
  ext t
  simp only [rot, tri, mem_insert, mem_singleton]
  tauto

@[simp] theorem Dart.rot_three (a : Dart) : a.rot.rot.rot = a := rfl

theorem Dart.mem_rot (h : a ∈ darts p T) : a.rot ∈ darts p T := by
  obtain ⟨h₁,h₂⟩ := mem_darts.mp h
  apply mem_darts.mpr
  refine ⟨by simpa using h₁, ?_⟩
  change 0 < det (p a.j) (p a.k) (p a.i)
  rw [det_cyc (p a.i) (p a.j) (p a.k)]
  exact h₂

theorem Dart.i_mem (a : Dart) : a.i ∈ a.tri := by simp [tri]
theorem Dart.j_mem (a : Dart) : a.j ∈ a.tri := by simp [tri]
theorem Dart.k_mem (a : Dart) : a.k ∈ a.tri := by simp [tri]

theorem Dart.unique (h : a.pos p) (h' : a'.pos p) (he : a.tri = a'.tri)
    (hi : a.i = a'.i) : a = a' := by
  obtain ⟨hij, hik, hjk⟩ := Dart.distinct h
  obtain ⟨hij', hik', hjk'⟩ := Dart.distinct h'
  have hj : a.j ∈ a'.tri := he ▸ a.j_mem
  have hk : a.k ∈ a'.tri := he ▸ a.k_mem
  simp only [Dart.tri, mem_insert, mem_singleton] at hj hk
  have hpair : (a.j = a'.j ∧ a.k = a'.k) ∨ (a.j = a'.k ∧ a.k = a'.j) := by
    grind
  rcases hpair with ⟨ej,ek⟩ | ⟨ej,ek⟩
  · cases a
    cases a'
    simp_all
  · unfold Dart.pos at h h'
    rw [hi,ej,ek,det_flip_right (p a'.i) (p a'.j) (p a'.k)] at h
    linarith

theorem Dart.corner (hp : Normal p) (hv : dual p T v) (ha : a ∈ darts p T) :
    Corner (p a.i) (p a.j) (p a.k) (v a.tri) := by
  obtain ⟨hs,ho⟩ := mem_darts.mp ha
  obtain ⟨hij,hik,hjk⟩ := Dart.distinct ho
  have h := (hv a.tri hs).2
  exact ⟨hp.unit _,hp.unit _,hp.unit _,hp.sep _ _ hij,hp.sep _ _ hjk,hp.sep _ _ hik.symm,
    h _ a.i_mem,h _ a.j_mem,h _ a.k_mem,ho⟩

theorem Dart.exists_of_cut (P : SimpleCut p b) (hs : s ∈ cells p b) :
    ∃ a ∈ darts p (cells p b), a.tri = s := by
  obtain ⟨i,j,k,_,_,_,he⟩ := Finset.card_eq_three.mp (mem_cells.mp hs).1
  subst s
  rcases (P.regular i j k hs).lt_or_gt with hn | hn
  · refine ⟨⟨j,i,k⟩, mem_darts.mpr ⟨?_,?_⟩,?_⟩
    · change ({j,i,k} : Triple) ∈ cells p b
      rw [Finset.insert_comm]
      exact hs
    · change 0 < det (p j) (p i) (p k)
      rw [det_flip (p i) (p j) (p k)]
      exact neg_pos.mpr hn
    · exact Finset.insert_comm _ _ _
  · exact ⟨⟨i,j,k⟩,mem_darts.mpr ⟨hs,hn⟩,rfl⟩

theorem Dart.at_label (P : SimpleCut p b) (hs : s ∈ cells p b) {i : Label} (hi : i ∈ s) :
    ∃ a ∈ darts p (cells p b), a.tri = s ∧ a.i = i := by
  obtain ⟨a,ha,h⟩ := Dart.exists_of_cut P hs
  subst s
  simp only [Dart.tri, mem_insert, mem_singleton] at hi
  rcases hi with h|h|h
  · exact ⟨a,ha,rfl,h.symm⟩
  · exact ⟨a.rot,Dart.mem_rot ha,a.rot_tri,h.symm⟩
  · exact ⟨a.rot.rot,Dart.mem_rot (Dart.mem_rot ha),by simp,h.symm⟩

def fiber (p : Label → Space) (T : Finset Triple) (s : Triple) :=
  (darts p T).filter fun a => a.tri = s

theorem Dart.fiber_eq (ha : a ∈ darts p T) :
    fiber p T a.tri = {a,a.rot,a.rot.rot} := by
  have hr := Dart.mem_rot ha
  have hrr := Dart.mem_rot hr
  ext e
  simp only [fiber, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨he,hte⟩
    have hi : e.i ∈ a.tri := hte ▸ e.i_mem
    simp only [Dart.tri, mem_insert, mem_singleton] at hi
    have hp := (mem_darts.mp he).2
    rcases hi with h|h|h
    · exact Or.inl (Dart.unique hp (mem_darts.mp ha).2 hte h)
    · exact Or.inr (Or.inl (Dart.unique hp (mem_darts.mp hr).2 (by simpa using hte) h))
    · exact Or.inr (Or.inr (Dart.unique hp (mem_darts.mp hrr).2 (by simpa using hte) h))
  · rintro (rfl|rfl|rfl)
    · exact ⟨ha,rfl⟩
    · exact ⟨hr,by simp⟩
    · exact ⟨hrr,by simp⟩

theorem Dart.sum_fiber (ha : a ∈ darts p T) (f : Dart → ℝ) :
    ∑ e ∈ fiber p T a.tri, f e = f a + f a.rot + f a.rot.rot := by
  obtain ⟨hij,hik,hjk⟩ := Dart.distinct (mem_darts.mp ha).2
  have h1 : a ≠ a.rot := fun h => hij (congrArg Dart.i h)
  have h2 : a ≠ a.rot.rot := fun h => hik (congrArg Dart.i h)
  have h3 : a.rot ≠ a.rot.rot := fun h => hjk (congrArg Dart.i h)
  rw [Dart.fiber_eq ha, sum_insert (by simp [h1,h2]), sum_insert (by simp [h3]),
    sum_singleton, add_assoc]

theorem sum_cells (p : Label → Space) (T : Finset Triple) (f : Dart → ℝ) :
    ∑ s ∈ T, ∑ a ∈ fiber p T s, f a = ∑ a ∈ darts p T, f a :=
  sum_fiberwise_of_maps_to (g := Dart.tri) (fun _ h => (mem_darts.mp h).1) f

theorem sum_rev {rev : Dart → Dart} (h : flipped p T rev) (f : Dart → ℝ) :
    ∑ a ∈ darts p T, f (rev a) = ∑ a ∈ darts p T, f a :=
  sum_nbij' rev rev (fun a ha => (h a ha).1) (fun a ha => (h a ha).1)
    (fun a ha => (h a ha).2.2.2) (fun a ha => (h a ha).2.2.2) (fun _ _ => rfl)

end Seven
