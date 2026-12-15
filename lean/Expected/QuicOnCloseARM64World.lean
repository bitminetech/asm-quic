import Expected.QuicOnCloseARM64
import Expected.QuicOnCloseHandoff
import Expected.QuicConnCloseARM64Baseline

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.PTOPeriodUncapped (apart extent connectionSize smoothOffset varianceOffset countOffset delayOffset)
open Quic.ConnClose (flagsOffset stateOffset errorOffset reasonOffset)
open Quic.Lookup (atByte)
variable {os : OS}

/-- Static addresses, permissions and loader grants. These depend only on
    the original arguments and installation, before executing the wrapper. -/
structure Installation (c : Call os) : Prop where
  closeText : Text c.d c.d.close.base (4 * Quic.ConnClose.ARM64.words.length)
  timerText : Text c.d c.d.close.timer (4 * Quic.CloseTimer.ARM64.words.length)
  ptoText : Text c.d c.d.close.pto (4 * Quic.PTOPeriodUncapped.ARM64.words.length)
  source : Quic.ConnClose.Linked.LoadedCall c.d.close c.s.mem.read8
  close_image : Quic.ConnClose.ARM64.HasImage c.d.close.base c.s.mem
  close_errorConn : apart c.d.codeWord 8 c.d.conn connectionSize
  close_errorClock : apart c.d.codeWord 8 c.d.clock 8
  close_errorStack : apart c.d.codeWord 8 (c.d.closeStack.base) 48
  close_reasonConn : apart c.d.reason 8 c.d.conn connectionSize
  close_reasonClock : apart c.d.reason 8 c.d.clock 8
  close_reasonError : apart c.d.reason 8 c.d.codeWord 8
  close_reasonStack : apart c.d.reason 8 (c.d.closeStack.base) 48
  close_codeConn : apart c.d.close.base (4 * Quic.ConnClose.ARM64.words.length) c.d.conn connectionSize
  close_readState : c.s.mem.canRead (c.d.conn + stateOffset) 8 = true
  close_readFlags : c.s.mem.canRead (c.d.conn + flagsOffset) 8 = true
  close_readError : c.s.mem.canRead c.d.codeWord 8 = true
  close_readPriorReason : c.s.mem.canRead (c.d.conn + reasonOffset) 8 = true
  close_readReason : c.s.mem.canRead c.d.reason 8 = true
  close_writeReason : c.s.mem.canWrite (c.d.conn + reasonOffset) 8 = true
  close_writeState : c.s.mem.canWrite (c.d.conn + stateOffset) 8 = true
  close_writeError : c.s.mem.canWrite (c.d.conn + errorOffset) 8 = true
  close_writeFlags : c.s.mem.canWrite (c.d.conn + flagsOffset) 8 = true
  timer_image : Quic.CloseTimer.ARM64.HasImage c.d.close.timer c.s.mem
  timer_ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (c.d.close.pto) c.s.mem
  timer_connStack : apart c.d.conn connectionSize (c.d.closeStack.base) 48
  timer_clockStack : apart c.d.clock 8 (c.d.closeStack.base) 48
  timer_codeStack : apart c.d.close.timer (4 * Quic.CloseTimer.ARM64.words.length) (c.d.closeStack.base) 48
  timer_ptoStack : apart (c.d.close.pto) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (c.d.closeStack.base) 48
  timer_codeConn : apart c.d.close.timer (4 * Quic.CloseTimer.ARM64.words.length) c.d.conn connectionSize
  timer_ptoConn : apart (c.d.close.pto) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) c.d.conn connectionSize
  timer_readClock : c.s.mem.canRead c.d.clock 8 = true
  timer_readVariance : c.s.mem.canRead (c.d.conn + varianceOffset) 8 = true
  timer_readSmooth : c.s.mem.canRead (c.d.conn + smoothOffset) 8 = true
  timer_readDelay : c.s.mem.canRead (c.d.conn + delayOffset) 8 = true
  timer_readCount : c.s.mem.canRead (c.d.conn + countOffset) 8 = true
  timer_writeCount : c.s.mem.canWrite (c.d.conn + countOffset) 8 = true
  timer_writeClose : c.s.mem.canWrite (c.d.conn + Quic.CloseTimer.ARM64.closeOffset) 8 = true
  timer_writeLoss : c.s.mem.canWrite (c.d.conn + Quic.CloseTimer.ARM64.lossOffset) 8 = true
  timer_writePing : c.s.mem.canWrite (c.d.conn + Quic.CloseTimer.ARM64.pingOffset) 8 = true
  timer_readStack : ∀ i : Fin 6, c.s.mem.canRead (c.d.closeStack.base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  timer_writeStack : ∀ i : Fin 6, c.s.mem.canWrite (c.d.closeStack.base + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Invocation (os : OS) where
  parent : Call os
  node : Node parent.d
  installed : parent.d.active → Installation parent

end Quic.OnClose.ARM64
