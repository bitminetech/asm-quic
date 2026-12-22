import Expected.QuicLookupBaseline
import Expected.QuicV3Simulation

namespace Quic.V3
open Quic.Baseline (Address)
open Quic.Lookup (atByte)
open Quic.Slot.Registered (Obs)
def ev (a : Args) (i : Nat) : Obs := (atByte a.entry i,none,none)
def load (a : Args) (i : Nat) (v : Address) (n : Nat) : Obs := (atByte a.entry i,some (v,n),none)
def putWord (a : Args) (i j : Nat) : Obs := (atByte a.entry i,none,some (a.slot j,8))

end Quic.V3
