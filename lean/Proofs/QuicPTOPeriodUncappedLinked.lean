import Expected.QuicPTOPeriodUncappedLinked

namespace Quic.PTOPeriodUncapped.Linked

theorem load_preserved (p : Profile) : LoadPreserved p := by
  intro c
  unfold Invocation.actualCall Invocation.actualEntry Invocation.displacement
  bv_omega

end Quic.PTOPeriodUncapped.Linked
