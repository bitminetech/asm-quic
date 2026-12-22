import Expected.QuicFrameAckDecoderLink

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.Lookup (Loan)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

variable {p : Profile} {b : Buffers}

def decoderLoan (p : Profile) (b : Buffers) : Loan :=
  ⟨Readable p b,Writable p b,Readable p b,
    fun x => Executable p b x ∨ (tripleCode p b).Contains x,[]⟩

namespace TripleSite
end TripleSite
end Quic.FrameAck.Registered
