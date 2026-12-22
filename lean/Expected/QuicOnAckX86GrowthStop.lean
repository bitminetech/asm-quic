import Expected.QuicCCAckedRFCX86_64Baseline
import Expected.QuicOnAckGrowthEnd
import Std.Tactic

namespace Quic.OnAck.X86_64
open X86
open Quic.OnAck.Registered
open Quic.CCAckedRFC.X86_64 (Fetched)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def growthReturn (b : Baseline.Address) := ReturnsAt b [10,101,107]

def growthRaw (b : Buffers) (s t : Cpu) : Prop :=
  ∃ es, EndsWith (growthReturn (b.child .growth)) es ∧
    Fetched (b.child .growth) s es t

end Quic.OnAck.X86_64
