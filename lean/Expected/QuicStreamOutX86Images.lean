import Expected.QuicStreamOutX86IndexImage
import Expected.QuicStreamOutX86GateImage
import Expected.QuicStreamOutX86PutCall
import Expected.QuicStreamOutX86RecordCall
import Expected.QuicStreamOutX86MarkCall
import Expected.QuicStreamOutX86RemoveCall
import Expected.QuicStreamOutX86WriterRun
import Expected.QuicStreamOutX86ABI

noncomputable section
namespace Quic.StreamOut.X86_64
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load)

variable {os : OS}

structure Images (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) where
  index : IndexImage a
  gate : GateImage a ring
  put : PutImage a
  record : RecordImage a
  mark : MarkImage a
  remove : RemoveImage a
  writer : WriterImage a layout ring

def children {a : Invocation os} {layout : WriterMap os.profile} {ring : Load os.profile}
    (_ : Images a layout ring) :=
  let data := removeChildren a (writerChild a layout ring)
  let indexed := indexChild a data
  gateChildren a ring (varintChildren a (recordChildren a (markChildren a indexed)))

end Quic.StreamOut.X86_64
