import Reference.QuicLayout

namespace Quic.StateSize
open Quic.Layout

/-- Fixed-size public API in docs/reference/node.md, ba439b5b07.
    Read only the independently accessible Config prefix. -/
def reference (config : Bytes) : Outcome := evaluate configPrefix resultSize config

def output (config : Bytes) : Option Nat :=
  match reference config with
  | .layout r => some r.stateSize
  | _ => none

def encoded (n : Nat) (i : Nat) := (EthLib.Base.ByteOrder.toLE 8 n).getD i 0

end Quic.StateSize
