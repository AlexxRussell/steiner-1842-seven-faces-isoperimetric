module

public import PrismProofs.Seven.SweepChoices
public import PrismProofs.Seven.SweepLocal
public import PrismProofs.Seven.SweepCount
public import PrismProofs.Seven.Endpoints
public import PrismProofs.Seven.TenTriangles
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Assemble the sweep and endpoint arguments, keeping the original
labels when passing to the finite incidence lemma. -/

open Finset
noncomputable section
namespace Seven

variable {p : Label → Space} {b : Label → ℝ} {s t : Triple} {i j k : Label}

theorem cells_size (ht : t ∈ cells p b) : t.card = 3 := (mem_cells.mp ht).1

theorem cells_count (P : SimpleCut p b) :
    (cells p b).card = 10 ∧ ∀ i : Label, ∃ t ∈ cells p b, i ∈ t := by
  obtain ⟨c,hc⟩ := choose_dir P
  apply sweep_count _ (directions p c) (fun t ht => cells_size ht)
  intro s hs d
  obtain ⟨t,ht,v,hv,hst,hm⟩ := sweep_attained P hc hs d
  apply card_eq_one_iff_existsUnique.mpr
  refine ⟨t,(sweep_iff P hc ht hv hst).mp hm,?_⟩
  intro u hu
  obtain ⟨hu',hsu,_⟩ := mem_filter.mp hu
  obtain ⟨hu3,w,hw⟩ := mem_cells.mp hu'
  have hw' := (sweep_iff P hc hu' hw hsu).mpr hu
  have ew := sweep_unique P hc ht hv hst hm hw'
  subst w
  exact eq_of_subset_of_card_le (fun i hi => P.exactThree t v (cells_size ht) hv i (hw.2 i hi))
    (by rw [hu3,cells_size ht])

private theorem extend_pair (ht : t ∈ cells p b) (hi : i ∈ t) (hj : j ∈ t) (hn : i ≠ j) :
    ∃ k : Label, t = {i,j,k} := by
  obtain ⟨k,hkt,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Triple).card < t.card by rw [card_pair hn,cells_size ht]; decide)
  simp only [mem_insert,mem_singleton,not_or] at hk
  have he : ({i,j,k} : Triple) ⊆ t := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  exact ⟨k,(eq_of_subset_of_card_le he (by
    rw [cells_size ht,card_triple_eq_three_iff.mpr ⟨hn,Ne.symm hk.1,Ne.symm hk.2⟩])).symm⟩

theorem pair_count (P : SimpleCut p b) (i j : Label) (hn : i ≠ j) :
    ((cells p b).filter fun t => i ∈ t ∧ j ∈ t).card ∈ ({0,2} : Finset ℕ) := by
  let a := (cells p b).filter fun t => i ∈ t ∧ j ∈ t
  by_cases h : a.Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨ht,hi,hj⟩ := mem_filter.mp ht
    obtain ⟨k,hk⟩ := extend_pair ht hi hj hn
    subst t
    obtain ⟨l,⟨hl,he⟩,hunique⟩ := opposite_cell P ht
    have hkl : k ≠ l := by
      intro ek
      subst l
      exact (mul_self_nonneg _).not_gt he
    have hd : ({i,j,k} : Triple) ≠ {i,j,l} := by
      obtain ⟨hik,hjk⟩ := (card_triple_eq_three_iff.mp (cells_size ht)).2
      intro hh
      have hm : k ∈ ({i,j,l} : Triple) := hh ▸ (by simp : k ∈ ({i,j,k} : Triple))
      simp [hik.symm,hjk.symm,hkl] at hm
    apply mem_insert_of_mem
    apply mem_singleton.mpr
    apply card_eq_two.mpr
    refine ⟨{i,j,k},{i,j,l},hd,?_⟩
    ext t
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ht',hi',hj'⟩
      obtain ⟨m,hm⟩ := extend_pair ht' hi' hj' hn
      subst t
      have hne := mul_ne_zero (P.regular i j k ht) (P.regular i j m ht')
      rcases hne.lt_or_gt with hneg|hpos
      · right
        rw [hunique m ⟨ht',hneg⟩]
      · left
        rw [same_cell_side P ht ht' hpos]
    · rintro (rfl|rfl)
      · exact ⟨ht,by simp,by simp⟩
      · exact ⟨hl,by simp,by simp⟩
  · exact mem_insert.mpr (Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)))

def deg (T : Finset Triple) (i : Label) := (T.filter fun t => i ∈ t).card

def Alternatives (T : Finset Triple) : Prop :=
  (∃ s : Triple, s.card = 3 ∧ 15 ≤ ∑ i ∈ s, deg T i) ∨
  (∃ s : Triple, s.card = 2 ∧ ∀ t ∈ T, (t ∩ s).card = 1)

theorem alternatives (P : SimpleCut p b) : Alternatives (cells p b) := by
  obtain ⟨ht,ha⟩ := cells_count P
  let e := Finset.equivFinOfCardEq ht
  let f := fun j : Fin 10 => (e.symm j).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hmem (j : Fin 10) : f j ∈ cells p b := (e.symm j).property
  have onto (t : Triple) (h : t ∈ cells p b) : ∃ j, f j = t :=
    ⟨e ⟨t,h⟩,by simp [f]⟩
  have him : univ.image f = cells p b := by
    ext t
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨j,rfl⟩; exact hmem j,onto t⟩
  have fil (u : Triple → Prop) [DecidablePred u] :
      (univ.filter fun j => u (f j)).card = ((cells p b).filter u).card := by
    rw [← card_image_of_injective _ inj,← filter_image,him]
  have hd (i : Label) : occ f i = deg (cells p b) i := fil (fun t => i ∈ t)
  have low (i : Label) : 3 ≤ occ f i := by
    rw [hd]
    exact sweep_degree _ (fun t h => cells_size h) (pair_count P) ha i
  have hp (i j : Label) (hn : i ≠ j) :
      (univ.filter fun u => i ∈ f u ∧ j ∈ f u).card ∈ ({0,2} : Finset ℕ) := by
    rw [fil (fun t => i ∈ t ∧ j ∈ t)]
    exact pair_count P i j hn
  rcases ten_triangles f inj (fun j => cells_size (hmem j)) low hp with
    ⟨s,hs,hdeg⟩ | ⟨s,hs,htrans⟩
  · exact Or.inl ⟨s,hs,by simpa only [hd] using hdeg⟩
  · refine Or.inr ⟨s,hs,?_⟩
    intro t h
    obtain ⟨j,rfl⟩ := onto t h
    exact htrans j

end Seven
