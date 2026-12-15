import Reference.QuicSlot

namespace Quic.StreamClose
open Quic.Slot

/-- The local STREAM_CLOSE event ends the application's sending side.
    RFC 9000 §3.1 leaves the FIN pending until the queued data can be sent.
    The generation, occupancy and flag layout are internal to asm-quic. -/
def mark (old : Word) : Word := old ||| 16

def update (table count handle : Word) (header : Word → Header)
    (flags : Word → Word) : Option (Word × Word) := do
  let slot ← resolve table count 352 handle header
  return (slot + 48, mark (flags slot))

def status : Word := 0

end Quic.StreamClose
