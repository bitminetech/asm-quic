import Proofs.QuicOnCloseARM64Input
import Expected.QuicOnCloseARM64World
import Proofs.QuicOnCloseValues

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)



theorem viewPublic (r : Passed c s)
    (values : Arguments c.d s.mem.read64) :
    ConnClose.ARM64.publicView s = c.d.publicClose := by
  change ConnClose.Registered.Public.mk s.pc
    ⟨ConnClose.ARM64.timerBase s.pc,(PTOPeriodUncapped.ARM64.ptr s 0),(PTOPeriodUncapped.ARM64.ptr s 1),s.sp,(PTOPeriodUncapped.ARM64.ptr s 30),
      s.mem.read64 (PTOPeriodUncapped.ARM64.ptr s 1),⟨2,s.mem.read64 ((PTOPeriodUncapped.ARM64.ptr s 0)+0x8e0),s.mem.read64 ((PTOPeriodUncapped.ARM64.ptr s 0)+0x8e8),
        s.mem.read64 ((PTOPeriodUncapped.ARM64.ptr s 0)+0x830),0⟩⟩ (PTOPeriodUncapped.ARM64.ptr s 2) (PTOPeriodUncapped.ARM64.ptr s 3) (s.mem.read64 ((PTOPeriodUncapped.ARM64.ptr s 0)+8))
    (decide (s.mem.read64 ((PTOPeriodUncapped.ARM64.ptr s 0)+88) = 0#64)) = _
  rw [r.pc,timerEq,r.slot,r.clock,r.error,r.reason,r.link,r.sp]
  rw [values.clock,values.smooth,values.variance,values.delay,values.state,values.prior]
  rfl

end Quic.OnClose.ARM64
