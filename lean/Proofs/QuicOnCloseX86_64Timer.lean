import Proofs.QuicOnCloseX86_64Across
import Expected.QuicOnCloseX86_64World
import Proofs.QuicOnCloseSites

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

structure Passed (s : Cpu) : Prop where
  kept : Kept c s
  pc : s.rip = c.d.close.base
  live : s.ms = none
  sp : s.regs.rsp = c.d.closeSP
  link : s.mem.readSize .q s.regs.rsp = c.d.close.returnPC
  slot : s.regs.rdi = c.d.conn
  clock : s.regs.rsi = c.d.clock
  error : s.regs.rdx = c.d.codeWord
  reason : s.regs.rcx = c.d.reason
  direction : s.flags.df = false

theorem destinationCanon (g : Installation c) : canonical c.d.close.base = true := by
  simpa [Quic.PTOPeriodUncapped.X86_64.address] using g.close_codeCanonical 0 (by decide)

theorem passed (h : Back c t es) (yes : c.d.active) (g : Installation c) :
    Passed c (launchClose c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  obtain ⟨_,_,regs,live,_,ambient⟩ := writeRun c h yes.1 yes.2
  refine ⟨(reached c h yes (destinationCanon c g)).2,rfl,live,(spEq c).symm,?_,?_,rfl,rfl,
    (outputEq c).symm,?_⟩
  · rw [closeResume]
    exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
  · change (written c t).regs.rdi = _
    rw [regs];rfl
  · change (written c t).flags.df = false
    have same := ambient.trans (abi.2.2.2.1.trans (launchAmbient c))
    exact (congrArg Prod.fst same).trans c.direction

theorem timerEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.CloseTimer.X86_64.Entry c.d.close.timer {s with rip := c.d.close.timer}
      c.d.d.w.readable c.d.d.w.exclusive c.d.d.w.executable := by
  have stack : Quic.CloseTimer.X86_64.stackBase {s with rip := c.d.close.timer} = c.d.closeStack.base := by
    change s.regs.rsp - 48 = _;rw [r.sp,bottom]
  have link : s.mem.readSize .q c.d.closeSP = c.d.close.returnPC := by rw [← r.sp];exact r.link
  constructor
  all_goals try simp only [stack,r.sp,r.slot,r.clock,link,ptoEq c]
  · exact imageAcross c r.kept g.timerText g.timer_image
  · exact imageAcross c r.kept g.ptoText g.timer_ptoImage
  · exact r.live
  · exact (spFacts c).1
  · exact (spFacts c).2.1
  · exact (spFacts c).2.2
  · exact r.direction
  · exact connExtent yes
  · exact a.clockSize
  · exact g.timer_stackCanonical
  · exact g.timer_stackReadable
  · exact g.timer_stackWritable
  · exact returnCanon c
  · exact g.timer_clockCanonical
  · exact g.timer_clockReadable
  · exact g.timer_connReadable
  · exact g.timer_connWritable
  · exact g.ptoText.valid
  · exact g.ptoText.exec
  · exact g.timer_ptoCanonical
  · exact g.timerText.valid
  · exact g.timerText.exec
  · exact g.timer_codeCanonical
  · exact a.separate yes
  · exact g.timer_connStack
  · exact g.timer_clockStack
  · exact g.timer_codeConn
  · exact g.timer_codeStack
  · exact g.timer_ptoConn
  · exact g.timer_ptoStack

end Quic.OnClose.X86_64
