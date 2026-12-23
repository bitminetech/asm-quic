import Expected.QuicUnprotectARM64Grants
import Expected.QuicUnprotectARM64Segment
namespace Quic.Unprotect.ARM64
open Arm64 Quic.Baseline
open Crypto.Baseline (BorrowScope)
open Quic.HeapFree.Registered (Event)

structure StartTrace where
  guard : List Event
  copy : SampleTrace
  launch : List Event

def StartPath (os : OS) (base : Address) (s t : State) (l : BorrowScope) (log : StartTrace) :=
  ∃ a b, Path (win os) base s log.guard a ∧ log.guard.length ≤ 17 ∧
    SamplePath os base a b log.copy ∧
    Path (win os) base b log.launch t ∧ log.launch.length = 4 ∧
    Quic.HpCore.ARM64.Entry os (childPC base) t ∧
    Quic.HpCore.ARM64.Grants os (childPC base) t l

structure PrefixTrace where
  start : StartTrace
  hp : Quic.HpCore.ARM64.Trace

def PrefixPath (os : OS) (base : Address) (s u : State) (l : BorrowScope) (log : PrefixTrace) :=
  ∃ t, StartPath os base s t l log.start ∧
    Quic.HpCore.ARM64.RunTo os (childPC base) t u log.hp

end Quic.Unprotect.ARM64
