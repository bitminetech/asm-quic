import Expected.QuicOnLossTimerRISCV64TidyEnv
import Expected.QuicOnLossTimerTrim
import Expected.QuicRingTidyRVTrace

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.OnLossTimer.Registered
open Quic.HeapAlloc (Bytes)
open Quic.RingTidy.RISCV64 (event prefixEvents scanEvents suffixEvents Fetched executePrefix executeScan executeSuffix)
open Quic.Put24.Contract (Profile)

abbrev TidyLog := List RingTidy.RISCV64.TraceEvent

def tidyRaw (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ steps, (tidyCall a s).run.run s = .ok (some steps) t

def tidyTrace (b : Buffers) (r : DetectLoss.Registered.Ring) (n : Nat) (m : Bytes) (_p : Profile) : TidyLog :=
  let base := b.child .tidy
  let ptr := b.connection + 2200
  [event base 0 (some (ptr + 0, 8)) none,
   event base 2 (some (ptr + 8, 8)) none, event base 4 (some (ptr + 16, 8)) none] ++
  scanEvents base (recordBase b r) (recordLive b r m) r.capacity r.head n ++
  [event base 34 none (some (ptr + 8, 8)), event base 36 none (some (ptr + 16, 8)),
   event base 38 none none, event base 40 none none]

def tidyReturn (a : Invocation) (ret : Address) (es : TidyLog) (s t : RAMMachine) : Prop :=
  let c := tidyCall a s
  tidyRaw a s t ∧ t.regs.get? .PC = some ret ∧
  (∀ e ∈ es, e.1 ≠ ret) ∧
  es = prefixEvents c ++ c.scanEvents ++ suffixEvents c ∧
  ∃ u, Fetched c.base executePrefix (prefixEvents c) s c.prefix ∧
    Fetched c.base executeScan c.scanEvents c.prefix u ∧
    Fetched c.base executeSuffix (suffixEvents c) u t

end Quic.OnLossTimer.RISCV64
