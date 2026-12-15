import Proofs.QuicOnCloseARM64Across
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

open Quic.PTOPeriodUncapped.ARM64 (ptr)

structure Passed (s : State) : Prop where
  kept : Kept c s
  pc : s.pc = c.d.close.base
  live : s.status = .Running
  sp : s.sp = c.d.closeSP
  link : ptr s 30 = c.d.close.returnPC
  slot : ptr s 0 = c.d.conn
  clock : ptr s 1 = c.d.clock
  error : ptr s 2 = c.d.codeWord
  reason : ptr s 3 = c.d.reason

theorem passed (h : Back c t es) (yes : c.d.active) : Passed c (launchClose c t) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  exact ⟨(reached c h yes).2,rfl,abi.1,abi.2.2.1.trans (spEq c).symm,
    (closeResume c).symm,rfl,rfl,rfl,(outputEq c).symm⟩

theorem timerEntry (a : Node c.d) (g : Installation c) (yes : c.d.active) (r : Passed c s) :
    Quic.CloseTimer.ARM64.Entry c.d.close.timer (s.setPC c.d.close.timer) := by
  have sp : (s.setPC c.d.close.timer).sp = c.d.closeSP := r.sp
  have link : ptr (s.setPC c.d.close.timer) 30 = c.d.close.returnPC := r.link
  have slot : ptr (s.setPC c.d.close.timer) 0 = c.d.conn := r.slot
  have clock : ptr (s.setPC c.d.close.timer) 1 = c.d.clock := r.clock
  have stack : Quic.CloseTimer.ARM64.stackBase (s.setPC c.d.close.timer) = c.d.closeStack.base := by
    rw [Quic.CloseTimer.ARM64.stackBase,sp,bottom]
  have aligned : c.d.closeSP.toNat % 16 = 0 := (spEq c).symm ▸ stackAligned c
  have enough : 48 ≤ c.d.closeSP.toNat := by
    rw [spEq]
    have le : 48 ≤ closeDepth os.profile := Nat.le_add_right _ _
    exact Nat.le_trans le c.loans.enough
  constructor
  all_goals try simp only [slot,clock,sp,link,stack,ptoEq c]
  · exact imageAcross c r.kept g.timerText g.timer_image
  · exact imageAcross c r.kept g.ptoText g.timer_ptoImage
  · exact rfl
  · exact r.live
  · exact aligned
  · exact enough
  · exact resumeAlign c
  · exact connExtent yes
  · exact a.clockSize
  · exact a.separate yes
  · exact g.timer_connStack
  · exact g.timer_clockStack
  · exact g.timer_codeStack
  · exact g.timer_ptoStack
  · exact g.timer_codeConn
  · exact g.timer_ptoConn
  · exact r.kept.readable _ _ (g.timer_readClock)
  · exact r.kept.readable _ _ (g.timer_readVariance)
  · exact r.kept.readable _ _ (g.timer_readSmooth)
  · exact r.kept.readable _ _ (g.timer_readDelay)
  · exact r.kept.readable _ _ (g.timer_readCount)
  · exact (r.kept.writeable _ _).trans (g.timer_writeCount)
  · exact (r.kept.writeable _ _).trans (g.timer_writeClose)
  · exact (r.kept.writeable _ _).trans (g.timer_writeLoss)
  · exact (r.kept.writeable _ _).trans (g.timer_writePing)
  · exact fun i => r.kept.readable _ _ (g.timer_readStack i)
  · exact fun i => (r.kept.writeable _ _).trans (g.timer_writeStack i)

end Quic.OnClose.ARM64
