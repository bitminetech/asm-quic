import Expected.QuicFrameAckX86SingleTrace

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os}

open Quic.Vget (relativeAddress)
variable {i : Nat}

structure SingleGrant (a : Invocation os) : Prop where
  code : (Quic.Baseline.Region.mk (a.b.child .single) Quic.Vget.X86_64.bytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .single,Quic.Vget.X86_64.bytes.length⟩
  canonicalCode : ∀ i < Quic.Vget.X86_64.bytes.length,
    canonical (relativeAddress (a.b.child .single) i) = true
  fixed : ∀ v, (Region.mk (a.b.child .single) Quic.Vget.X86_64.bytes.length).Contains v → untouched os.profile a.b v
  initial :
    Quic.Vget.X86_64.memoryImage (a.b.child .single) a.initial.mem = Quic.Vget.X86_64.bytes

end Quic.FrameAck.X86_64
