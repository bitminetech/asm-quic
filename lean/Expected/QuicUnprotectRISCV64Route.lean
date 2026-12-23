import Expected.QuicUnprotectRISCV64Grants
import Expected.QuicUnprotectRISCV64Segment
noncomputable section
namespace Quic.Unprotect.RISCV64
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

structure StartTrace where
  guard : List Event
  copy : SampleTrace
  launch : List Event

def StartPath (p : Placement) (base : Address) (s t : RAMMachine) (l : Native.Rights) (log : StartTrace) :=
  ∃ a b, Path base s log.guard a ∧ log.guard.length ≤ 24 ∧
    SamplePath base a b log.copy ∧
    Path base b log.launch t ∧ log.launch.length = 8 ∧
    Quic.HpCore.RISCV64.Entry p (childPC base) t l ∧
    Quic.HpCore.RISCV64.Grants p (childPC base) t l

structure PrefixTrace where
  start : StartTrace
  hp : Quic.HpCore.RISCV64.Trace

def PrefixPath (p : Placement) (base : Address) (s u : RAMMachine) (l : Native.Rights) (log : PrefixTrace) :=
  ∃ t, StartPath p base s t l log.start ∧
    Quic.HpCore.RISCV64.RunTo p (childPC base) t u l log.hp

end Quic.Unprotect.RISCV64
