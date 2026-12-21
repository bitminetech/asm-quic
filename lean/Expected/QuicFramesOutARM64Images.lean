import Expected.QuicFramesOutARM64AppCall
import Expected.QuicFramesOutARM64PendingCall
import Expected.QuicFramesOutARM64AckCall
import Expected.QuicFramesOutARM64SpaceCall
import Expected.QuicFramesOutARM64GateImage
import Expected.QuicFramesOutARM64PutCall
import Expected.QuicFramesOutARM64RecordCall
import Expected.QuicFramesOutARM64MarkCall
import Expected.QuicFramesOutARM64LengthCall
import Expected.QuicFramesOutARM64CopyCall
import Expected.QuicFramesOutARM64ABI

noncomputable section
namespace Quic.FramesOut.ARM64
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)


variable {os : OS}

structure Images (a : Invocation os) (d : AppMap os.profile) (ring : Load os.profile) where
  pending : PendingImage a
  ack : AckImage a
  space : SpaceImage a
  gate : GateImage a ring
  put : PutImage a
  length : LengthImage a
  copy : CopyImage a
  record : RecordImage a
  mark : MarkImage a
  app : AppImage a d

def noChildren : Children Arm64.State := ⟨Empty,fun _ _ _ => False,fun _ _ _ _ => False⟩

def children {a : Invocation os} {d : AppMap os.profile} {ring : Load os.profile}
    (img : Images a d ring) :=
  let out := appChildren a d (spaceChildren a noChildren)
  let body := lengthChildren a (copyChildren a (recordChildren a (markChildren a out)))
  let data := gateChildren a ring (varintChildren a body)
  pendingChildren a (ackChildren a img.ack data)

end Quic.FramesOut.ARM64
