import Proofs.QuicOnCloseX86_64Timer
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

theorem transitionEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.ConnClose.X86_64.Entry c.d.close.base s c.d.d.w.readable c.d.d.w.exclusive c.d.d.w.executable := by
  have stack : Quic.CloseTimer.X86_64.stackBase s = c.d.closeStack.base := by
    rw [Quic.CloseTimer.X86_64.stackBase,r.sp,bottom]
  constructor
  all_goals try simp only [r.slot,r.clock,r.reason,r.error,stack,timerEq c]
  · exact imageAcross c r.kept g.closeText g.close_loadedImage
  · exact r.pc
  · exact timerEntry c a g yes r
  · exact g.closeText.valid
  · exact g.closeText.exec
  · exact g.close_codeCanonical
  · exact g.close_codeConn
  · exact c.loans.errorSize
  · exact g.close_errorConn
  · exact g.close_errorClock
  · exact g.close_errorStack
  · exact c.loans.reasonSize
  · exact g.close_reasonConn
  · exact g.close_reasonClock
  · exact g.close_reasonError
  · exact g.close_reasonStack
  · exact c.loans.reasonSize.1
  · exact g.close_reasonCanonical
  · exact g.close_reasonRead
  · exact (connExtent yes).1
  · exact a.clockAligned
  · exact c.loans.errorSize.1
  · exact g.close_errorCanonical
  · exact g.close_errorRead
  · exact g.close_connRead
  · exact g.close_connWrite

theorem closeEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.ConnClose.X86_64.EntryAt c.d.close (enter c s) :=
  ⟨transitionEntry c a g yes r,r.link,sourceLoaded c.loans g.source r.kept⟩

end Quic.OnClose.X86_64
