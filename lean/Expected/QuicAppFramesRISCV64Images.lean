import Expected.QuicAppFramesRISCV64IndexCall
import Expected.QuicAppFramesRISCV64GateImage
import Expected.QuicAppFramesRISCV64PutCall
import Expected.QuicAppFramesRISCV64RecordCall
import Expected.QuicAppFramesRISCV64MarkCall
import Expected.QuicAppFramesRISCV64WriterRun
import Expected.QuicAppFramesRISCV64ABI

noncomputable section
namespace Quic.AppFrames.RISCV64
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)

structure Images (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) where
  index : IndexImage a
  gate : GateImage a ring
  put : PutImage a
  record : RecordImage a
  mark : MarkImage a
  writer : WriterImage a layout ring

def children {a : Invocation} {layout : WriterMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a layout ring) :=
  let indexed := indexChildren a (writerChild a layout ring)
  gateChildren a ring (varintChildren a img.put (recordChildren a (markChildren a indexed)))

end Quic.AppFrames.RISCV64
