module

public import PrismProofs.Seven.Angles
public import PrismProofs.Seven.Near.Constants
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Turn the signed local inequalities into sums over an arbitrary
collection of ten triangles. The two alternatives use different prices. -/

noncomputable section
open Finset Real
open scoped InnerProductSpace
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {v : Triple → Space}
  {T : Finset Triple} {rev : Dart → Dart} {a : Dart} {S s : Triple}

def Dart.ray (p : Label → Space) (v : Triple → Space) (a : Dart) : ℝ :=
  ratio (p a.i) (p a.j) (v a.tri)

theorem Dart.angle_rays (p : Label → Space) (v : Triple → Space) (a : Dart) :
    a.ang p v = arctan (a.ray p v) + arctan (a.rot.rot.ray p v) := by
  simp only [ang, turn, ray, rot_tri]
  rfl

theorem Dart.ray_pos (P : Normal p) (hv : dual p T v) (ha : a ∈ darts p T) :
    0 < a.ray p v + a.rot.rot.ray p v := by
  have h := Dart.corner P hv ha
  have hr : ⟪p a.i,p a.k⟫_ℝ < 1 := by rw [real_inner_comm]; exact h.rp
  simp only [ray,rot_tri]
  apply pos_of_mul_pos_right _ (mul_pos (sub_pos.mpr h.pq) (sub_pos.mpr hr)).le
  change 0 < _ * (ratio (p a.i) (p a.j) (v a.tri) + ratio (p a.k) (p a.i) (v a.tri))
  rw [← corner_sin h]
  exact mul_pos (corner_hp h) h.orient

theorem Dart.paid_eq (P : Normal p) (hv : dual p T v) (ha : a ∈ darts p T) :
    charge (hs (v a.tri)) (a.ray p v) = a.paid p v := by
  have h := Dart.corner P hv ha
  unfold charge ray paid
  rw [corner_dsq h, mul_div_cancel_right₀ _ (by positivity)]

def gain (p : Label → Space) (v : Triple → Space) (a : Dart) :=
  a.paid p v + a.rot.paid p v + a.rot.rot.paid p v

def precise (p : Label → Space) (v : Triple → Space) (a : Dart) : Prop :=
  prismEq (a.rot.ray p v) (a.rot.rot.ray p v) (a.ray p v)

theorem Dart.rows (H : LocalBounds) (P : Normal p) (hv : dual p T v)
    (ha : a ∈ darts p T) :
    let x := a.rot.ray p v
    let y := a.rot.rot.ray p v
    let z := a.ray p v
    (poleRow x y z ≤ gain p v a ∧ (poleRow x y z = gain p v a → precise p v a)) ∧
    (∀ i j k, markRow i j k x y z < gain p v a) := by
  have h := Dart.corner P hv ha
  have hb := Dart.mem_rot ha
  have hc := Dart.mem_rot hb
  have h₁ := Dart.ray_pos P hv ha
  have h₂ := Dart.ray_pos P hv hb
  have h₃ := Dart.ray_pos P hv hc
  simp only [rot_three] at h₂ h₃
  have eq : hs (v a.tri) = a.rot.ray p v * a.rot.rot.ray p v +
      a.rot.rot.ray p v * a.ray p v + a.ray p v * a.rot.ray p v - 1 := by
    simp only [ray, rot_tri]
    change hs (v a.tri) = ratio (p a.j) (p a.k) (v a.tri) * ratio (p a.k) (p a.i) (v a.tri) +
      ratio (p a.k) (p a.i) (v a.tri) * ratio (p a.i) (p a.j) (v a.tri) +
      ratio (p a.i) (p a.j) (v a.tri) * ratio (p a.j) (p a.k) (v a.tri) - 1
    linarith only [corner_sum h]
  have hh := H _ _ _ _ (corner_hp h) eq (by rwa [add_comm])
    (by rwa [add_comm]) (by rwa [add_comm])
  have hq := Dart.paid_eq P hv hb
  have hr := Dart.paid_eq P hv hc
  simp only [rot_tri] at hq hr
  dsimp only at hh ⊢
  rw [hq,hr,Dart.paid_eq P hv ha, show a.rot.paid p v + a.rot.rot.paid p v +
    a.paid p v = gain p v a by unfold gain; ring] at hh
  refine ⟨?_,hh.2⟩
  rcases hh.1 with ht|⟨he,he'⟩
  · exact ⟨ht.le,fun hf => (ht.ne hf).elim⟩
  · exact ⟨he.le,fun _ => he'⟩

def tag (S : Triple) (i : Label) : Bool := decide (i ∈ S)

def bill (p : Label → Space) (v : Triple → Space) (w d : Label → ℝ) (a : Dart) :=
  w a.i * a.ang p v + d a.i

def markCost (S : Triple) (p : Label → Space) (v : Triple → Space) :=
  bill p v (fun i => price (tag S i)) (fun i => bonus (tag S i))
def poleCost (S : Triple) (p : Label → Space) (v : Triple → Space) :=
  bill p v (fun i => high (tag S i)) (fun _ => 0)

def paidSum (p : Label → Space) (T : Finset Triple) (v : Triple → Space) (s : Triple) :=
  ∑ a ∈ fiber p T s, a.paid p v

def markSum (p : Label → Space) (T : Finset Triple) (v : Triple → Space) (S s : Triple) :=
  -(9936/1000) + ∑ a ∈ fiber p T s, markCost S p v a

def poleSum (p : Label → Space) (T : Finset Triple) (v : Triple → Space) (S s : Triple) :=
  3*tan5 - 2*theta*priceA - π*priceB + ∑ a ∈ fiber p T s, poleCost S p v a

theorem mark_cell (H : LocalBounds) (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hs : s ∈ cells p b) (S : Triple) :
    markSum p (cells p b) v S s < paidSum p (cells p b) v s := by
  obtain ⟨a,ha,rfl⟩ := Dart.exists_of_cut P hs
  have hh := (Dart.rows H P.toNormal hv ha).2 (tag S a.i) (tag S a.j) (tag S a.k)
  unfold markSum paidSum
  rw [Dart.sum_fiber ha,Dart.sum_fiber ha]
  apply lt_of_eq_of_lt _ hh
  simp only [markCost,bill,Dart.angle_rays,Dart.rot_three,markRow]
  change _ + (price (tag S a.i) * _ + bonus (tag S a.i) +
    (price (tag S a.j) * _ + bonus (tag S a.j)) +
    (price (tag S a.k) * _ + bonus (tag S a.k))) = _
  ring

theorem pole_cell_at (H : LocalBounds) (P : Normal p) (hv : dual p T v)
    (ha : a ∈ darts p T) (hm : a.i ∈ S) (hn : (a.tri ∩ S).card = 1) :
    poleSum p T v S a.tri ≤ paidSum p T v a.tri ∧
    (poleSum p T v S a.tri = paidSum p T v a.tri → precise p v a) := by
  have hu := card_eq_one_iff_existsUnique.mp hn
  have uniq {i : Label} (hi : i ∈ a.tri) (hi' : i ∈ S) : a.i = i :=
    hu.unique (mem_inter.mpr ⟨a.i_mem,hm⟩) (mem_inter.mpr ⟨hi,hi'⟩)
  have hd := Dart.distinct (mem_darts.mp ha).2
  have hj : a.j ∉ S := fun h => hd.1 (uniq a.j_mem h)
  have hk : a.k ∉ S := fun h => hd.2.1 (uniq a.k_mem h)
  have ep : poleSum p T v S a.tri =
      poleRow (a.rot.ray p v) (a.rot.rot.ray p v) (a.ray p v) := by
    unfold poleSum
    rw [Dart.sum_fiber ha]
    simp only [poleCost,bill,Dart.angle_rays,Dart.rot_three,poleRow,
      show a.rot.i = a.j from rfl,show a.rot.rot.i = a.k from rfl,
      tag,high,hm,hj,hk,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]
    ring
  unfold paidSum
  rw [ep,Dart.sum_fiber ha]
  exact (Dart.rows H P hv ha).1

theorem pole_cell (H : LocalBounds) (P : SimpleCut p b) (hv : dual p (cells p b) v)
    (hs : s ∈ cells p b) (hn : (s ∩ S).card = 1) :
    poleSum p (cells p b) v S s ≤ paidSum p (cells p b) v s := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s ∩ S).card by omega)
  obtain ⟨a,ha,he,hei⟩ := Dart.at_label P hs (mem_inter.mp hi).1
  subst s i
  exact (pole_cell_at H P.toNormal hv ha (mem_inter.mp hi).2 hn).1

end Seven
