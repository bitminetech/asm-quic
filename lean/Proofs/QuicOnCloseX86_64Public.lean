import Proofs.QuicOnCloseX86_64Input
import Expected.QuicOnCloseX86_64World
import Proofs.QuicOnCloseValues

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

theorem viewPublic (r : Passed c s)
    (values : Arguments c.d (s.mem.readSize .q)) :
    ConnClose.X86_64.publicView (enter c s) = c.d.publicClose := by
  change ConnClose.Registered.Public.mk s.rip
    ⟨ConnClose.X86_64.timerBase s.rip,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,
      s.mem.readSize .q s.regs.rsi,⟨2,s.mem.readSize .q (s.regs.rdi+0x8e0),s.mem.readSize .q (s.regs.rdi+0x8e8),
        s.mem.readSize .q (s.regs.rdi+0x830),0⟩⟩ s.regs.rdx s.regs.rcx (s.mem.readSize .q (s.regs.rdi+8))
    (decide (s.mem.readSize .q (s.regs.rdi+88) = 0#64)) = _
  rw [r.pc,timerEq,r.slot,r.clock,r.error,r.reason,r.link,r.sp]
  rw [values.clock,values.smooth,values.variance,values.delay,values.state,values.prior]
  rfl

end Quic.OnClose.X86_64
