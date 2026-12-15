import Expected.QuicOnCloseX86_64
import Expected.QuicOnCloseHandoff
import Expected.QuicConnCloseX86_64Baseline

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address)
open Quic.PTOPeriodUncapped.X86_64 (address)
open Quic.PTOPeriodUncapped (apart extent connectionSize smoothOffset varianceOffset countOffset delayOffset)
open Quic.ConnClose (flagsOffset stateOffset errorOffset reasonOffset)
open Quic.Lookup (atByte)
variable {os : OS}

def enter (c : Call os) (s : Cpu) : Quic.ConnClose.X86_64.State :=
  ⟨s,c.d.d.w.readable,c.d.d.w.exclusive,c.d.d.w.executable⟩

/-- Static addresses, permissions and loader grants. These depend only on
    the original arguments and installation, before executing the wrapper. -/
structure Installation (c : Call os) : Prop where
  closeText : Text c.d c.d.close.base Quic.ConnClose.X86_64.image.length
  timerText : Text c.d c.d.close.timer Quic.CloseTimer.X86_64.byteImage.length
  ptoText : Text c.d c.d.close.pto Quic.PTOPeriodUncapped.X86_64.byteImage.length
  source : Quic.ConnClose.Linked.LoadedCall c.d.close c.s.mem.read
  close_loadedImage : Quic.ConnClose.X86_64.memoryImage c.d.close.base c.s.mem = Quic.ConnClose.X86_64.image
  close_codeCanonical : ∀ i, i < Quic.ConnClose.X86_64.image.length → canonical (address c.d.close.base i) = true
  close_codeConn : apart c.d.close.base Quic.ConnClose.X86_64.image.length c.d.conn connectionSize
  close_errorConn : apart c.d.codeWord 8 c.d.conn connectionSize
  close_errorClock : apart c.d.codeWord 8 c.d.clock 8
  close_errorStack : apart c.d.codeWord 8 (c.d.closeStack.base) 56
  close_reasonConn : apart c.d.reason 8 c.d.conn connectionSize
  close_reasonClock : apart c.d.reason 8 c.d.clock 8
  close_reasonError : apart c.d.reason 8 c.d.codeWord 8
  close_reasonStack : apart c.d.reason 8 (c.d.closeStack.base) 56
  close_reasonCanonical : canonical c.d.reason = true
  close_reasonRead : ∀ i < 8, c.d.d.w.readable (address c.d.reason i)
  close_errorCanonical : canonical c.d.codeWord = true
  close_errorRead : ∀ i < 8, c.d.d.w.readable (address c.d.codeWord i)
  close_connRead : ∀ off ∈ [stateOffset, flagsOffset, reasonOffset],
    canonical (c.d.conn + off) = true ∧ ∀ i < 8, c.d.d.w.readable (address (c.d.conn + off) i)
  close_connWrite : ∀ off ∈ [stateOffset, flagsOffset, errorOffset, reasonOffset],
    canonical (c.d.conn + off) = true ∧ ∀ i < 8, c.d.d.w.exclusive (address (c.d.conn + off) i)
  timer_image : Quic.CloseTimer.X86_64.memoryImage c.d.close.timer c.s.mem = Quic.CloseTimer.X86_64.byteImage
  timer_ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (c.d.close.pto) c.s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  timer_stackCanonical : ∀ i, i < 56 → canonical (address (c.d.closeStack.base) i) = true
  timer_stackReadable : ∀ i, i < 56 → c.d.d.w.readable (address (c.d.closeStack.base) i)
  timer_stackWritable : ∀ i, i < 48 → c.d.d.w.exclusive (address (c.d.closeStack.base) i)
  timer_clockCanonical : canonical c.d.clock = true
  timer_clockReadable : ∀ i, i < 8 → c.d.d.w.readable (address c.d.clock i)
  timer_connReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (c.d.conn + off) = true ∧ ∀ i, i < 8 → c.d.d.w.readable (address (c.d.conn + off) i)
  timer_connWritable : ∀ off ∈ [countOffset, Quic.CloseTimer.X86_64.closeOffset, Quic.CloseTimer.X86_64.lossOffset, Quic.CloseTimer.X86_64.pingOffset],
    canonical (c.d.conn + off) = true ∧ ∀ i, i < 8 → c.d.d.w.exclusive (address (c.d.conn + off) i)
  timer_ptoCanonical : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → canonical (address (c.d.close.pto) i) = true
  timer_codeCanonical : ∀ i, i < Quic.CloseTimer.X86_64.byteImage.length → canonical (address c.d.close.timer i) = true
  timer_connStack : apart c.d.conn connectionSize (c.d.closeStack.base) 56
  timer_clockStack : apart c.d.clock 8 (c.d.closeStack.base) 56
  timer_codeConn : apart c.d.close.timer Quic.CloseTimer.X86_64.byteImage.length c.d.conn connectionSize
  timer_codeStack : apart c.d.close.timer Quic.CloseTimer.X86_64.byteImage.length (c.d.closeStack.base) 56
  timer_ptoConn : apart (c.d.close.pto) Quic.PTOPeriodUncapped.X86_64.byteImage.length c.d.conn connectionSize
  timer_ptoStack : apart (c.d.close.pto) Quic.PTOPeriodUncapped.X86_64.byteImage.length (c.d.closeStack.base) 56

structure Invocation (os : OS) where
  parent : Call os
  node : Node parent.d
  installed : parent.d.active → Installation parent

end Quic.OnClose.X86_64
