import Expected.QuicFrameCloseX86Children

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

structure DrainLease {os : OS} (a : Invocation os) : Prop where
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read →
    Quic.ConnDrain.X86_64.memoryImage (Quic.ConnDrain.X86_64.short (timerProfile os.profile)) a.b.drain m = Quic.ConnDrain.X86_64.image (Quic.ConnDrain.X86_64.short (timerProfile os.profile)) ∧
    Quic.CloseTimer.X86_64.memoryImage a.b.timer m = Quic.CloseTimer.X86_64.byteImage ∧
    Quic.PTOPeriodUncapped.X86_64.memoryImage a.b.period m = Quic.PTOPeriodUncapped.X86_64.byteImage

end Quic.FrameClose.X86_64
