import Expected.QuicOnStreamFrameX86Children


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

variable {os : OS}

def LimitLease (a : Invocation os) : Prop :=
  ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read →
    Quic.RxLimits.X86_64.HasImage a.b.limitsEntry m

end Quic.OnStreamFrame.X86_64
