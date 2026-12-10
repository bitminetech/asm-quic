import Expected.QuicCloseTimerLinked

namespace Quic.CloseTimer.Linked

theorem binding_equal : CallBindingExpected := by
  intro p slide
  cases p <;> constructor <;> simp only [sites, callEncoding] <;> bv_omega

end Quic.CloseTimer.Linked
