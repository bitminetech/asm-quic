import Expected.QuicFrameAckARM64SingleTrace

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os}

open Arm64
structure SingleGrant (a : Invocation os) : Prop where
  code : (Quic.Baseline.Region.mk (a.b.child .single) Quic.Vget.ARM64.imageBytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .single,Quic.Vget.ARM64.imageBytes.length⟩
  fixed : ∀ v, (Region.mk (a.b.child .single) Quic.Vget.ARM64.imageBytes.length).Contains v → untouched os.profile a.b v
  initial : Quic.Vget.ARM64.HasImage (a.b.child .single) a.initial.mem

end Quic.FrameAck.ARM64
