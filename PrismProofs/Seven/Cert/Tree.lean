module

public import PrismProofs.Seven.Cert.Leaf

@[expose] public section

/-! Soundness of a complete single-row certificate and its assembly rule.
Splitting a tree across multiple proofs limits the cost per kernel check. -/

noncomputable section
namespace Seven.Cert

def Solves (neg : Bool) (r : Row) (B : Box) : Prop :=
  ∀ {H x y z : ℝ}, AtBox B neg H x y z → r.wins H x y z

variable {neg : Bool} {r : Row} {B : Box} {H x y z : ℝ}

theorem join (i : Axis) (l : Solves neg r (B.mapSide i Part.left))
    (u : Solves neg r (B.mapSide i Part.right)) : Solves neg r B := by
  intro H x y z h
  exact (h.cut i).elim (fun h' => l h') (fun h' => u h')

theorem skip_false (ha : Analytic) (hb : AtBox B neg H x y z)
    (he : excluded B neg = true) : False := by
  cases neg
  · change B.wrongOrder = true at he
    rw [hb.correct] at he
    contradiction
  · obtain ⟨t,ht,hr⟩ := ha.charts hb
    rw [← evaluated_v] at hr
    change (packed B true).test.strict (grid true) = true at he
    rw [← evaluated_p _ _ t] at he
    have hp := (evaluated B true t).test.pos ha.poly ht he
    exact (hr.test rfl).not_gt hp

theorem Tree.sound (ha : Analytic) (q : Tree) (hc : q.check neg r B = true) :
    Solves neg r B := by
  induction q generalizing B with
  | skip =>
    intro H x y z hb
    exact (skip_false ha hb hc).elim
  | near L =>
    intro H x y z hb
    simp only [Tree.check,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hn,hr⟩,hl⟩,he⟩ := hc
    have hn' : neg = false := by cases neg <;> simp at hn ⊢
    subst neg r
    obtain ⟨t,ht,hf⟩ := ha.charts hb
    rw [← evaluated_v] at hf
    rw [← evaluated_p _ _ t] at he
    have h := L.at_of_enclose ha.poly ht (evaluated B false t) hf.pos he
    exact ha.localBound hb.ord (near_local hf h hl)
  | close L =>
    intro H x y z hb
    simp only [Tree.check,Bool.and_eq_true_iff] at hc
    obtain ⟨t,ht,hf⟩ := ha.charts hb
    rw [← evaluated_v] at hf
    rw [← evaluated_p _ _ t] at hc
    exact bounded_wins ha ht (evaluated B neg t) hf hc.1.1 hc.1.2 hc.2
  | split i a b ia ib =>
    rw [Tree.check] at hc
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact join i (ia hl) (ib hr)

def Coverage : Prop :=
  ∀ (neg : Bool) (r : Row), Analytic → Solves neg r full

theorem sorted (ha : Analytic) (cov : Coverage) : SortedBounds := by
  intro H x y z hp hf hz hy hs
  have o : Ordered H x y z := ⟨hp,hf,hz,hy,hs⟩
  have allrows (r : Row) : r.wins H x y z := by
    rcases lt_or_ge z 0 with h|h
    · exact cov true r ha (neg_full o h)
    · exact cov false r ha (pos_full o h)
  have hpole := allrows .pole
  have h0 := allrows .zero
  have h1 := allrows .one
  have h2 := allrows .two
  have h3 := allrows .three
  simp only [Row.wins, Row.score, total, true_and, false_and, or_false,
    reduceCtorEq] at hpole h0 h1 h2 h3
  exact ⟨hpole,h0,h1,h2,h3⟩

end Seven.Cert
