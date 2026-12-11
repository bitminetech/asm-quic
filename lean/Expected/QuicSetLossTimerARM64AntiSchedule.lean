import Expected.QuicSetLossTimerARM64AntiFinish
import Expected.QuicSetLossTimerARM64ProbeSchedule

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def publicAntiGate (base conn candidate server flags : Word) : List Event :=
  [(addr base 63, [], []), (addr base 64, [], [])] ++
    if candidate ≠ unset then [] else
      [(addr base 65, [(conn + 16, 8)], []), (addr base 66, [], [])] ++
        if server ≠ 0#64 then [] else
          [(addr base 67, [(conn + flagsOffset, 8)], []), (addr base 68, [], []),
            (addr base 69, [], [])] ++
            if candidate = unset ∧ server = 0#64 ∧ flags &&& 8#64 = 0#64 then
              [(addr base 70, [], []), (addr base 71, [], [])]
            else []

def publicAntiFinish (base sp conn clock candidate server flags : Word) (r : Recovery) : List Event :=
  publicAntiGate base conn candidate server flags ++
    if candidate = unset ∧ server = 0#64 ∧ flags &&& 8#64 = 0#64 then
      publicProbeCompute .antiDeadlock base sp conn clock r.now
        ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩ ++
        [(addr base 87, [], [])]
    else []

def antiFinishTrace (base : Word) (s : State) : List Event :=
  publicAntiFinish base s.sp (ptr s 19) (savedClockAddress s) (ptr s 21)
    (s.mem.read64 (serverAddress s)) (s.mem.read64 (probeFlagsAddress s))
    (recovery s.mem.read64 (ptr s 19) (savedClockAddress s))

def AntiFinishScheduleExpected : Prop :=
  ∀ base s, AntiFinishEntry base s →
    ∃ t, LinkedFetched base s (antiFinishTrace base s) t ∧ (antiFinishTrace base s).length ≤ 53 ∧
      t.pc = addr base 88 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 19 = ptr s 19 ∧ ptr t 21 = antiCandidate s ∧ ProbeScratch s.sp s.mem t.mem

end Quic.SetLossTimer.ARM64
