import Expected.QuicOnStreamFrameARM64Children


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

variable {os : OS}

def LimitLease (a : Invocation os) : Prop :=
  ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Quic.RxLimits.ARM64.HasImage a.b.limitsEntry m

end Quic.OnStreamFrame.ARM64
