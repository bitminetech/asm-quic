import Expected.QuicFrameAckPairLink

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.V2.Registered (Lease frameSize)
def stack (p : Profile) (b : Buffers) : Region :=
  ⟨childSP p b - BitVec.ofNat 64 (frameSize p),frameSize p + p.stack⟩

def loan (p : Profile) (b : Buffers) (exec : Address → Prop) : Lease :=
  ⟨(b.scratch p).Contains,(b.scratch p).Contains,(b.scratch p).Contains,exec,[]⟩

variable {p : Profile} {b : Buffers}

end Quic.FrameAck.Registered.PairCall
