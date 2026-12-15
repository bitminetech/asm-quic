import Proofs.QuicOnCloseARM64Timer
import Expected.QuicOnCloseARM64World
import Proofs.QuicOnCloseSites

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



theorem transitionEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.ConnClose.ARM64.Entry c.d.close.base s := by
  have stack : Quic.CloseTimer.ARM64.stackBase s = c.d.closeStack.base := by
    rw [Quic.CloseTimer.ARM64.stackBase,r.sp,bottom]
  constructor
  all_goals try simp only [r.slot,r.clock,r.reason,r.error,stack,timerEq c]
  · exact imageAcross c r.kept g.closeText g.close_image
  · exact r.pc
  · exact timerEntry c a g yes r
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
  · exact (connExtent yes).1
  · exact a.clockAligned
  · exact c.loans.errorSize.1
  · exact g.close_codeConn
  · exact r.kept.readable _ _ (g.close_readState)
  · exact r.kept.readable _ _ (g.close_readFlags)
  · exact r.kept.readable _ _ (g.close_readError)
  · exact r.kept.readable _ _ (g.close_readPriorReason)
  · exact r.kept.readable _ _ (g.close_readReason)
  · exact (r.kept.writeable _ _).trans (g.close_writeReason)
  · exact (r.kept.writeable _ _).trans (g.close_writeState)
  · exact (r.kept.writeable _ _).trans (g.close_writeError)
  · exact (r.kept.writeable _ _).trans (g.close_writeFlags)

theorem closeEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.ConnClose.ARM64.EntryAt c.d.close s :=
  ⟨transitionEntry c a g yes r,r.link,sourceLoaded c.loans g.source r.kept.outside⟩

end Quic.OnClose.ARM64
