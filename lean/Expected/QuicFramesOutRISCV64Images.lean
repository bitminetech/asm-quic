import Expected.QuicFramesOutRISCV64AppCall
import Expected.QuicFramesOutRISCV64PendingCall
import Expected.QuicFramesOutRISCV64AckCall
import Expected.QuicFramesOutRISCV64SpaceCall
import Expected.QuicFramesOutRISCV64GateImage
import Expected.QuicFramesOutRISCV64PutCall
import Expected.QuicFramesOutRISCV64RecordCall
import Expected.QuicFramesOutRISCV64MarkCall
import Expected.QuicFramesOutRISCV64LengthCall
import Expected.QuicFramesOutRISCV64CopyCall
import Expected.QuicFramesOutRISCV64ABI
import Expected.QuicFramesOutRISCV64CopyImage

noncomputable section
namespace Quic.FramesOut.RISCV64
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM


structure Images (a : Invocation) (d : AppMap .linuxRV) (ring : Load .linuxRV) where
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

def noChildren : Children RAMMachine := ⟨Empty,fun _ _ _ => False,fun _ _ _ _ => False⟩

def children {a : Invocation} {d : AppMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a d ring) :=
  let out := appChildren a d (spaceChildren a noChildren)
  let body := lengthChildren a (copyChildren a (recordChildren a (markChildren a out)))
  let data := gateChildren a ring (varintChildren a img.put body)
  pendingChildren a (ackChildren a img.ack data)

end Quic.FramesOut.RISCV64
