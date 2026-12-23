import Expected.QuicUnprotectX86Grants
import Expected.QuicUnprotectX86Segment
namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Crypto.Baseline (Authority)
open Quic.HeapFree.Registered (Event)

structure StartTrace where
  guard : List Event
  copy : SampleTrace
  launch : List Event

def StartPath (os : OS) (base : Val) (s t : Cpu) (l : Authority) (log : StartTrace) :=
  ∃ a b, Path base s log.guard a ∧ log.guard.length ≤ 20 ∧
    SamplePath base a b log.copy ∧
    Path base b log.launch t ∧ log.launch.length = 5 ∧
    Quic.HpCore.X86_64.Entry os (childPC base) t ∧
    Quic.HpCore.X86_64.Grants os (childPC base) t l

structure PrefixTrace where
  start : StartTrace
  hp : Quic.HpCore.X86_64.Trace

def PrefixPath (os : OS) (base : Val) (s u : Cpu) (l : Authority) (log : PrefixTrace) :=
  ∃ t, StartPath os base s t l log.start ∧
    Quic.HpCore.X86_64.RunTo os (childPC base) t u l log.hp

end Quic.Unprotect.X86_64
