import Expected.QuicFrameCloseARM64Children

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

structure DrainLease {os : OS} (a : Invocation os) : Prop where
  clock : a.initial.mem.canRead a.b.now 8 = true
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    Quic.ConnDrain.ARM64.HasImage a.b.drain m ∧
    Quic.CloseTimer.ARM64.HasImage a.b.timer m ∧
    Quic.PTOPeriodUncapped.ARM64.HasImage a.b.period m

end Quic.FrameClose.ARM64
