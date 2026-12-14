import Expected.QuicSetLossTimerRFCARM64Deadline

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def originAddress (path : ProbeCall) (s : State) : Word :=
  match path with
  | .inFlight => ptr s 22 + 64
  | .antiDeadlock => s.mem.read64 (s.sp + 64)

def originTrace (path : ProbeCall) (base : Word) (s : State) : List Event :=
  match path with
  | .inFlight => [(addr base 66, [(originAddress path s, 8)], [])]
  | .antiDeadlock => [(addr base 99, [(s.sp + 64, 8)], []),
                       (addr base 100, [(originAddress path s, 8)], [])]

def OriginExpected : Prop :=
  ∀ (path : ProbeCall) base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base (path.resume + 4) →
    (match path with
     | .inFlight => True
     | .antiDeadlock => s.spAligned = true ∧ s.mem.canRead (s.sp+64) 8 = true) →
    s.mem.canRead (originAddress path s) 8 = true →
    Retired (program base) s (originTrace path base s)
      ((s.writeReg64 (.gpr 9) (s.mem.read64 (originAddress path s))).setPC
        (addr base path.addition))

end Quic.SetLossTimer.RFC9002.ARM64
