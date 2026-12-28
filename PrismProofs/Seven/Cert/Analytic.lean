module

public import PrismProofs.Seven.Cert.Packed
public import PrismProofs.Seven.Cert.Rates
public import PrismProofs.Seven.Cert.Negative
public import PrismProofs.Seven.Cert.Lines
public import PrismProofs.Seven.Cert.Tree
public import PrismProofs.Seven.Near.Finish

@[expose] public section

namespace Seven.Cert

theorem analytic : Analytic :=
  ⟨polynomial_sign,charts positive_frame negative_frame,angle_envelopes,rate_bound,Near.local_bound⟩

end Seven.Cert
