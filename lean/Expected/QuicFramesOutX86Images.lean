import Expected.QuicFramesOutX86AppCall
import Expected.QuicFramesOutX86PendingCall
import Expected.QuicFramesOutX86AckCall
import Expected.QuicFramesOutX86SpaceCall
import Expected.QuicFramesOutX86GateImage
import Expected.QuicFramesOutX86PutCall
import Expected.QuicFramesOutX86RecordCall
import Expected.QuicFramesOutX86MarkCall
import Expected.QuicFramesOutX86LengthCall
import Expected.QuicFramesOutX86CopyCall
import Expected.QuicFramesOutX86ABI

noncomputable section
namespace Quic.FramesOut.X86_64
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)
open X86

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

def noChildren : Children Cpu := ⟨Empty,fun _ _ _ => False,fun _ _ _ _ => False⟩

def children {a : Invocation os} {d : AppMap os.profile} {ring : Load os.profile}
    (img : Images a d ring) :=
  let out := appChildren a d (spaceChildren a noChildren)
  let body := lengthChildren a (copyChildren a (recordChildren a (markChildren a out)))
  let data := gateChildren a ring (varintChildren a body)
  pendingChildren a (ackChildren a img.ack data)

end Quic.FramesOut.X86_64
