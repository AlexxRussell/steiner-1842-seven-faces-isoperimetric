import Seven.Cert.Packed
import Seven.Cert.Rates
import Seven.Cert.Negative
import Seven.Cert.Lines
import Seven.Cert.Tree
import Seven.Near.Finish

namespace Seven.Cert

theorem analytic : Analytic :=
  ⟨polynomial_sign,charts positive_frame negative_frame,angle_envelopes,rate_bound,Near.local_bound⟩

end Seven.Cert
#print axioms Seven.Cert.analytic
