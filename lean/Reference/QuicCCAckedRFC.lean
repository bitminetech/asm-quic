import Reference.QuicCCAcked

namespace Quic.CCAckedRFC

open Quic.CCAcked

/-- RFC 9002 §7.8 and Appendix B.5. The caller supplies its public
underutilization assessment for the ACK batch. Zero permits NewReno
growth. Every nonzero word suppresses growth. -/
def transition (state : CongestionState) (sentTime size windowUnderused : Word) : Result :=
  if windowUnderused = 0 then
    Quic.CCAcked.transition state sentTime size
  else
    ⟨0, state⟩

end Quic.CCAckedRFC
