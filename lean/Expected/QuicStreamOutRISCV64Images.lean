import Expected.QuicStreamOutRISCV64IndexImage
import Expected.QuicStreamOutRISCV64GateImage
import Expected.QuicStreamOutRISCV64PutCall
import Expected.QuicStreamOutRISCV64RecordCall
import Expected.QuicStreamOutRISCV64MarkCall
import Expected.QuicStreamOutRISCV64RemoveCall
import Expected.QuicStreamOutRISCV64WriterRun
import Expected.QuicStreamOutRISCV64ABI

noncomputable section
namespace Quic.StreamOut.RISCV64
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load)

structure Images (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) where
  index : IndexImage a
  gate : GateImage a ring
  put : PutImage a
  record : RecordImage a
  mark : MarkImage a
  remove : RemoveImage a
  writer : WriterImage a layout ring

def children {a : Invocation} {layout : WriterMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a layout ring) :=
  let data := removeChildren a (writerChild a layout ring)
  let indexed := indexChild a data
  gateChildren a ring (varintChildren a img.put (recordChildren a (markChildren a indexed)))

end Quic.StreamOut.RISCV64
