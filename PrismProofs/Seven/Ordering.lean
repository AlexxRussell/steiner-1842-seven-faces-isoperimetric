module

public import PrismProofs.Seven.Prices
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Reduction to one ordering of the three signed coordinates. -/
noncomputable section
namespace Seven.Ordering
open Real

def Pole (G x y z : ℝ) : Prop :=
  poleRow x y z < G ∨ (poleRow x y z = G ∧ prismEq x y z)

structure All (G x y z : ℝ) : Prop where
  first : Pole G x y z
  second : Pole G y x z
  third : Pole G z y x
  marks : ∀ i j k, markRow i j k x y z < G

variable {G x y z H : ℝ}

theorem Pole.tail (h : Pole G x y z) : Pole G x z y := by
  have he : poleRow x z y = poleRow x y z := by unfold poleRow; ring
  unfold Pole
  rw [he]
  rcases h with h|⟨hh,hx,hy,hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨hh,hx,hz,hy⟩

theorem Pole.exchange (h : Pole G x y z) (hy : y ≤ x) : Pole G y x z := by
  rcases hy.eq_or_lt with he|he
  · simpa [he] using h
  have hba : 0 < priceB-priceA := by
    have hp : 2 < √(5:ℝ) := by
      nlinarith [sqrt_nonneg (5:ℝ),sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
    unfold priceB priceA
    linarith
  have hp := mul_pos hba (sub_pos.mpr (arctan_strictMono he))
  have ht : poleRow y x z < poleRow x y z := by
    unfold poleRow
    linarith
  have hu : poleRow x y z ≤ G := h.elim le_of_lt (fun h' => h'.1.le)
  exact Or.inl (ht.trans_le hu)

theorem All.left (h : All G x y z) : All G y x z := by
  refine ⟨h.second,h.first,h.third.tail,?_⟩
  intro i j k
  have e : markRow i j k y x z = markRow j i k x y z := by unfold markRow; ring
  rw [e]
  exact h.marks j i k

theorem All.right (h : All G x y z) : All G x z y := by
  refine ⟨h.first.tail,h.third.tail,h.second.tail,?_⟩
  intro i j k
  have e : markRow i j k x z y = markRow i k j x y z := by unfold markRow; ring
  rw [e]
  exact h.marks i k j

theorem ordered (sorted : SortedBounds) (hp : 0 < H)
    (hf : H = x*y+y*z+z*x-1) (hyz : z ≤ y) (hxy : y ≤ x) (hs : 0 < y+z)
    (hg : charge H x + charge H y + charge H z = G) : All G x y z := by
  have h := sorted H x y z hp hf hyz hxy hs
  dsimp only at h
  rw [hg] at h
  obtain ⟨ha,h0,h1,h2,h3⟩ := h
  have hf' : Pole G x y z := ha
  refine ⟨hf',hf'.exchange hxy,(hf'.tail.exchange (hyz.trans hxy)).tail,?_⟩
  have hz := arctan_strictMono.monotone hyz
  have hy := arctan_strictMono.monotone hxy
  intro i j k
  cases i <;> cases j <;> cases k <;>
    first
    | exact h0
    | exact h1
    | exact h2
    | exact h3
    | (norm_num [markRow,bonus,price] at h1 h2 ⊢; linarith)

theorem arrange (hs : SortedBounds) (hp : 0 < H) (hf : H = x*y+y*z+z*x-1)
    (hu : 0 < x+y) (hv : 0 < y+z) (hw : 0 < z+x) :
    All (charge H x + charge H y + charge H z) x y z := by
  rcases le_total y x with hy|hy
  · rcases le_total z y with hz|hz
    · exact ordered hs hp hf hz hy hv rfl
    · rcases le_total z x with hx|hx
      · exact (ordered hs hp (x:=x) (y:=z) (z:=y) (by rw [hf]; ring)
          hz hx (by linarith) (by ring)).right
      · exact (ordered hs hp (x:=z) (y:=x) (z:=y) (by rw [hf]; ring)
          hy hx hu (by ring)).left.right
  · rcases le_total z x with hz|hz
    · exact (ordered hs hp (x:=y) (y:=x) (z:=z) (by rw [hf]; ring)
        hz hy (by linarith) (by ring)).left
    · rcases le_total z y with hx|hx
      · exact (ordered hs hp (x:=y) (y:=z) (z:=x) (by rw [hf]; ring)
          hz hx hw (by ring)).right.left
      · exact (ordered hs hp (x:=z) (y:=y) (z:=x) (by rw [hf]; ring)
          hy hx (by linarith) (by ring)).left.right.left

theorem all_of_sorted (hs : SortedBounds) : LocalBounds := by
  intro H x y z hp hf hu hv hw
  have h := arrange hs hp hf hu hv hw
  exact ⟨h.first,h.marks⟩

end Seven.Ordering
