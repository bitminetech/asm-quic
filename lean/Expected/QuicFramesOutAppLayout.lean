import Expected.QuicFramesOutAppCall
import Expected.QuicAppFramesWriter

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

structure ApplicationLink where
  profile : Profile
  ret : Address
  child : AppFrames.Registered.Callee → Address

def appQuery (b : Buffers) (n : Nat) : AppFrames.Request :=
  {b.q with
    skip := (b.start + n) % 8
    room := 1184 - (b.start + n)
    roomBound := by omega}

def applicationBuffers (b : Buffers) (s : State) (d : ApplicationLink) :
    AppFrames.Registered.Buffers :=
  ⟨b.child .application,b.fp d.profile - BitVec.ofNat 64 d.profile.stack,d.ret,
    b.arena,scratchAt d.profile b 0,b.packet,
    b.output + BitVec.ofNat 64 ((b.start + s.app.wire.length) / 8 * 8),
    scratchAt d.profile b 32,b.connOffset,b.table,b.slots,appQuery b s.app.wire.length,
    s.app.flags,s.app.pending,s.app.connSent,s.app.gate,d.child⟩

abbrev appBuf (p : Profile) (b : Buffers) (q : State) (r : Address) (targets : ApplicationTargets) :=
  applicationBuffers b q ⟨p,r,targets⟩

structure AppMap (p : Profile) where
  calls : AppFrames.Registered.Calls p
  targets : ApplicationTargets
  writer : AppFrames.Registered.WriterMap p
  ring : Load p

end Quic.FramesOut.Registered
