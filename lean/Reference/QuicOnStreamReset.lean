import Reference.QuicSlot
import Reference.QuicStreamResetLocal

namespace Quic.OnStreamReset
open Quic.HeapAlloc

/-- The validated STREAM_RESET event contains a generation-tagged handle
    at byte 16 and an application error code at byte 24. A stale handle
    or an out-of-range index is a successful no-op. -/
def selected (table count handle : Slot.Word) (header : Slot.Word → Slot.Header) :=
  Slot.result table count 352 handle header

def Result (table count handle : Slot.Word) (header : Slot.Word → Slot.Header)
    (n code : Nat) (m : Bytes) (tx rx : List Nat) (final : Bytes) : Prop :=
  let stream := selected table count handle header
  if stream = 0 then final = m
  else StreamResetLocal.Result n stream.toNat code m tx rx final

def status : Slot.Word := 0

end Quic.OnStreamReset
