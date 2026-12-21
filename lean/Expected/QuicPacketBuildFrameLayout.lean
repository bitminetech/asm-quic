import Expected.QuicPacketBuildShared
import Expected.QuicPacketBuildExecution
import Expected.QuicFramesOutBudget
import Expected.QuicFramesOutExecution
import Expected.QuicAckFrameRegions

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

abbrev FrameTargets := FramesOut.Registered.Callee → Address

def framesSite (p : Profile) : Site p := ⟨3,by cases p <;> decide⟩

def framesText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .frames,(FramesOut.Registered.fetchImage p).length⟩

structure FramesText (p : Profile) (b : Buffers) (targets : FrameTargets) : Prop where
  valid : (framesText p b).Valid
  fixed : ∀ v, (framesText p b).Contains v → untouched p b v
  state : b.state.Disjoint (framesText p b)
  outer : (framesText p b).Disjoint (b.code p)
  child : ∀ k, FramesOut.Registered.used p k → ¬ (framesText p b).Contains (targets k)
  separate : ∀ k, FramesOut.Registered.used p k → ¬ (b.code p).Contains (targets k)
  distinct : ∀ i j, FramesOut.Registered.used p i → FramesOut.Registered.used p j →
    targets i = targets j → i = j

structure FrameMap (p : Profile) where
  calls : FramesOut.Registered.Calls p
  targets : FrameTargets
  app : FramesOut.Registered.AppMap p
  ring : Load p
  ack : AckFrame.Registered.Calls p

def frameBuf (p : Profile) (b : Buffers) (n : Nat) (ret : Address) (targets : FrameTargets) :
    FramesOut.Registered.Buffers :=
  ⟨b.child .frames,childSP p b,ret,b.arena,scratchAt p b 0,b.packet,b.output,scratchAt p b 24,
    b.connOffset,b.table,b.slots,b.q,n,b.space,b.phase,b.now,b.received,b.ranges,
    b.handshakeKeys,b.appKeys,b.error,b.cryptoOffset,b.cryptoSize,b.cryptoSent,b.ackCount,b.ackAt,
    b.errorBound,b.cryptoBound,b.flags,b.pending,b.sent,b.gate,targets⟩

end Quic.PacketBuild.Registered
