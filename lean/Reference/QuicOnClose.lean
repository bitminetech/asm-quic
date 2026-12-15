import Reference.QuicSlot
import Reference.QuicConnClose

namespace Quic.OnClose

open Quic.Slot

structure Fields where
  state : Word
  flags : Word
  reason : Word
  smooth : Word
  variance : Word
  delay : Word

/-- The application's local close request uses the connection table and
    reason codes of the node contract. RFC 9000 §10.2.1 defines the closing
    state. The application code is forwarded without interpretation. -/
def request (v : Fields) (code now : Word) : Option ConnClose.Transition :=
  (ConnClose.reference v.state (v.flags ||| 1024) v.reason code 1 now
    v.smooth v.variance v.delay).2

def update (table count handle : Word) (header : Word → Header)
    (fields : Word → Fields) (code now : Word) : Option (Word × ConnClose.Transition) := do
  let slot ← resolve table count 2520 handle header
  let change ← request (fields slot) code now
  return (slot, change)

def status : Word := 0

end Quic.OnClose
