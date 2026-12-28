module

public import PrismProofs.Seven.Cert.Algebra
public import PrismProofs.Seven.Cert.Charts

@[expose] public section

/-! Evaluate each formal expression simultaneously in the checked integer
encoding and in the reals. The relation is preserved by construction. -/

noncomputable section
namespace Seven.Cert

def PolynomialSign : Prop :=
  ∀ {s : Grid} {t : Point} {p : P} {v : ℝ}, Rep s t p v →
    t.nonneg → p.ok s = true → 0 ≤ v

structure Eval (s : Grid) (t : Point) where
  p : P
  v : ℝ
  proof : Rep s t p v

namespace Eval

variable {s : Grid} {t : Point}

def const (n : ℤ) : Eval s t := ⟨lit n, ik n, rep_lit s t n⟩
def X (s : Grid) (t : Point) : Eval s t := ⟨pX s,t.x,rep_X s t⟩
def Y (s : Grid) (t : Point) : Eval s t := ⟨pY s,t.y,rep_Y s t⟩
def Z (s : Grid) (t : Point) : Eval s t := ⟨pZ s,t.z,rep_Z s t⟩

instance : Add (Eval s t) where
  add a b := ⟨a.p+b.p,a.v+b.v,a.proof.add b.proof⟩
instance : Sub (Eval s t) where
  sub a b := ⟨a.p-b.p,a.v-b.v,a.proof.sub b.proof⟩
instance : Mul (Eval s t) where
  mul a b := ⟨a.p*b.p,a.v*b.v,a.proof.mul b.proof⟩

theorem nonneg (a : Eval s t) (ps : PolynomialSign) (ht : t.nonneg) (h : a.p.ok s = true) :
    0 ≤ a.v := ps a.proof ht h

theorem le (a b : Eval s t) (ps : PolynomialSign) (ht : t.nonneg)
    (h : (b.p - a.p).ok s = true) : a.v ≤ b.v :=
  sub_nonneg.mp ((b-a).nonneg ps ht h)

theorem pos (a : Eval s t) (ps : PolynomialSign) (ht : t.nonneg) (h : a.p.strict s = true) :
    0 < a.v := by
  have hl : ik 1 ≤ a.v := (const 1).le a ps ht h
  have h1 : 0 < ik 1 := by norm_num [ik]
  exact h1.trans_le hl

end Eval

def Branch.map {α β : Type} (f : Branch α) (g : α → β) : Branch β :=
  ⟨g f.num,g f.raw,g f.cap⟩

def Frame.map {α β : Type} (f : Frame α) (g : α → β) : Frame β :=
  ⟨g f.test,g f.w,g f.x,g f.y,g f.z,f.a.map g,f.b.map g,f.c.map g⟩

def evaluated (B : Box) (neg : Bool) (t : Point) : Frame (Eval (grid neg) t) :=
  build Eval.const B neg (Eval.X _ t) (Eval.Y _ t) (Eval.Z _ t)

theorem evaluated_p (B : Box) (neg : Bool) (t : Point) :
    (evaluated B neg t).map Eval.p = packed B neg := by
  cases neg <;> rfl

theorem evaluated_v (B : Box) (neg : Bool) (t : Point) :
    (evaluated B neg t).map Eval.v = actual B neg t := by
  cases neg <;> rfl

variable {s : Grid} {t : Point}

theorem cost_p (w : Rates) (L : Lines) (f : Frame (Eval s t)) :
    (cost Eval.const w L f).p = cost lit w L (f.map Eval.p) := rfl

theorem cost_v (w : Rates) (L : Lines) (f : Frame (Eval s t)) :
    (cost Eval.const w L f).v = cost ik w L (f.map Eval.v) := rfl

theorem margin_p (neg : Bool) (f : Frame (Eval s t)) (u a b c : Eval s t) :
    (margin Eval.const neg f u a b c).p =
      margin lit neg (f.map Eval.p) u.p a.p b.p c.p := rfl

theorem margin_v (neg : Bool) (f : Frame (Eval s t)) (u a b c : Eval s t) :
    (margin Eval.const neg f u a b c).v =
      margin ik neg (f.map Eval.v) u.v a.v b.v c.v := rfl

end Seven.Cert
