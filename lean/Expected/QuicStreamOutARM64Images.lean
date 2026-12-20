import Expected.QuicStreamOutARM64IndexImage
import Expected.QuicStreamOutARM64GateImage
import Expected.QuicStreamOutARM64PutCall
import Expected.QuicStreamOutARM64RecordCall
import Expected.QuicStreamOutARM64MarkCall
import Expected.QuicStreamOutARM64RemoveCall
import Expected.QuicStreamOutARM64WriterRun
import Expected.QuicStreamOutARM64ABI

noncomputable section
namespace Quic.StreamOut.ARM64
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

end Quic.StreamOut.ARM64
