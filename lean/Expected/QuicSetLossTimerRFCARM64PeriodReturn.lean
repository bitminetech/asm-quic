import Expected.QuicSetLossTimerRFCARM64PeriodCall

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def selectedPeriod (s : State) : Word :=
  if ptr s 0 = 0 then s.mem.read64 (s.sp + 56) else unset

def periodReturnTrace (path : ProbeCall) (base : Word) (s : State) : List Event :=
  let k := path.resume
  (addr base k, [], []) ::
    if ptr s 0 = 0 then
      [(addr base (k + 1), [(s.sp + 56, 8)], []), (addr base (k + 2), [], [])]
    else [(addr base (k + 3), [], [])]

def PeriodReturnExpected : Prop :=
  ∀ path base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base path.resume → s.spAligned = true →
    (ptr s 0 = 0 → s.mem.canRead (s.sp + 56) 8 = true) →
    Retired (program base) s (periodReturnTrace path base s)
      ((s.writeReg64 .x0 (selectedPeriod s)).setPC (addr base (path.resume + 4)))

end Quic.SetLossTimer.RFC9002.ARM64
