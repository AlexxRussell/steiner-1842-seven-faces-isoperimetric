module

public import Mathlib.Tactic.DeriveFintype
public import PrismProofs.Seven.Base
public import PrismProofs.Seven.Prices

@[expose] public section

/-! A cyclically oriented triangle with a distinguished directed edge. -/
open Finset
open scoped InnerProductSpace
noncomputable section
namespace Seven

structure Dart where
  i : Label
  j : Label
  k : Label
deriving DecidableEq, Fintype

def Dart.tri (a : Dart) : Triple := {a.i,a.j,a.k}
def Dart.rot (a : Dart) : Dart := ⟨a.j,a.k,a.i⟩
def Dart.pos (p : Label → Space) (a : Dart) : Prop :=
  0 < det (p a.i) (p a.j) (p a.k)

def darts (p : Label → Space) (T : Finset Triple) : Finset Dart := by
  classical
  exact univ.filter (fun a => a.tri ∈ T ∧ a.pos p)

@[simp]
theorem mem_darts {p T a} : a ∈ darts p T ↔ a.tri ∈ T ∧ a.pos p := by
  classical
  simp [darts]

def flipped (p : Label → Space) (T : Finset Triple) (rev : Dart → Dart) : Prop :=
  ∀ a ∈ darts p T, rev a ∈ darts p T ∧ (rev a).i = a.j ∧ (rev a).j = a.i ∧ rev (rev a) = a

def dual (p : Label → Space) (T : Finset Triple) (v : Triple → Space) : Prop :=
  ∀ s ∈ T, hit p unitLevels s (v s)

def Dart.ang (p : Label → Space) (v : Triple → Space) (a : Dart) : ℝ :=
  turn (p a.i) (p a.j) (p a.k) (v a.tri)
def Dart.raw (p : Label → Space) (v : Triple → Space) (a : Dart) : ℝ :=
  dsq (p a.i) (p a.j) * ratio (p a.i) (p a.j) (v a.tri)
def Dart.paid (p : Label → Space) (v : Triple → Space) (a : Dart) : ℝ :=
  fee (dsq (p a.i) (p a.j)) (ratio (p a.i) (p a.j) (v a.tri))

end Seven
