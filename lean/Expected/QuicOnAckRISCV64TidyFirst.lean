import Expected.QuicOnAckRISCV64GrowthTrace
import Expected.QuicOnAckRISCV64TidyEnv
import Expected.QuicOnAckTrim
import Expected.QuicRingTidyRVTrace

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.RingTidy.RISCV64 (Fetched executePrefix executeScan executeSuffix prefixEvents scanEvents suffixEvents)
abbrev TidyLog := List RingTidy.RISCV64.TraceEvent

def tidyRaw (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ steps, (tidyCall a s).run.run s = .ok (some steps) t

def tidyReturn (a : Invocation) (ret : Address) (es : TidyLog) (s t : RAMMachine) : Prop :=
  let c := tidyCall a s
  tidyRaw a s t ∧ t.regs.get? .PC = some ret ∧
  (∀ e ∈ es, e.1 ≠ ret) ∧
  es = prefixEvents c ++ c.scanEvents ++ suffixEvents c ∧
  ∃ u, Fetched c.base executePrefix (prefixEvents c) s c.prefix ∧
    Fetched c.base executeScan c.scanEvents c.prefix u ∧
    Fetched c.base executeSuffix (suffixEvents c) u t

end Quic.OnAck.RISCV64
