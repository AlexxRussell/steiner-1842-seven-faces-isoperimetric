module

public import PrismProofs.Seven.Cert.Analytic
public import PrismProofs.Seven.Cert.Coverage
public import PrismProofs.Seven.Ordering

@[expose] public section

namespace Seven

theorem local_certified : LocalBounds :=
  Ordering.all_of_sorted (Cert.sorted Cert.analytic Cert.Data.complete)

end Seven
