import Expected.QuicOnAckRecordLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
def goneBuffers (p : Profile) (b : Buffers) : RecordGone.Registered.Buffers :=
  ⟨b.child .gone,b.arena,recordIn p b,childSP p b,b.entry+BitVec.ofNat 64 (Call.retire.next p),b.extent⟩

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v : Address}

end Quic.OnAck.Registered
