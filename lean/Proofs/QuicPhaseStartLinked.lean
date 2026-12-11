import Expected.QuicPhaseStartLinked

namespace Quic.PhaseStart.Linked

theorem binding_equal : CallBindingExpected := by
  intro p slide
  cases p <;> constructor <;> simp only [sites, callEncoding] <;> bv_omega

end Quic.PhaseStart.Linked
