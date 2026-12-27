import Seven.Cert.Analytic
import Seven.Cert.Coverage
import Seven.Ordering

namespace Seven

theorem local_certified : LocalBounds :=
  Ordering.all_of_sorted (Cert.sorted Cert.analytic Cert.Data.complete)

end Seven
#print axioms Seven.local_certified
