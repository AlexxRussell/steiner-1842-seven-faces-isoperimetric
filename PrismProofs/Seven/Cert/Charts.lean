module

public import PrismProofs.Seven.Cert.Boxes

@[expose] public section

noncomputable section
namespace Seven.Cert

def PositiveFrames : Prop :=
  ∀ {H x y z p P q Q r R : ℝ}, Ordered H x y z → 0 ≤ z →
      0 < P → 0 < Q → 0 < R →
      p/P = 1/(1+x) → q/Q = 1/(1+y) → r/R = 1/(1+z) →
      Represents (posFrame ik p P q Q r R) false H x y z

def NegativeFrames : Prop :=
  ∀ {H x y z a c d t p e : ℝ}, Ordered H x y z → z < 0 →
      0 < c → 0 < t → 0 < e →
      a/c = H/(H+1+y) → d/t = 1/(1-z) → p/e = (1-z)/(1+y) →
      Represents (negFrame ik a c d t p e) true H x y z

theorem charts (pos : PositiveFrames) (neg : NegativeFrames) : Charts := by
  intro B n H x y z h
  obtain ⟨a,ha,ha',ha''⟩ := h.first.param
  obtain ⟨b,hb,hb',hb''⟩ := h.second.param
  obtain ⟨c,hc,hc',hc''⟩ := h.third.param
  refine ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,?_⟩
  cases n
  · exact pos h.ord h.side ha' hb' hc' ha'' hb'' hc''
  · exact neg h.ord h.side ha' hb' hc' ha'' hb'' hc''

end Seven.Cert
