import Expected.QuicAppFramesARM64IndexCall
import Expected.QuicAppFramesARM64GateImage
import Expected.QuicAppFramesARM64PutCall
import Expected.QuicAppFramesARM64RecordCall
import Expected.QuicAppFramesARM64MarkCall
import Expected.QuicAppFramesARM64WriterRun
import Expected.QuicAppFramesARM64ABI

noncomputable section
namespace Quic.AppFrames.ARM64
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)

variable {os : OS}

structure Images (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) where
  index : IndexImage a
  gate : GateImage a ring
  put : PutImage a
  record : RecordImage a
  mark : MarkImage a
  writer : WriterImage a layout ring

def children {a : Invocation os} {layout : WriterMap os.profile} {ring : Load os.profile}
    (_ : Images a layout ring) :=
  let indexed := indexChildren a (writerChild a layout ring)
  gateChildren a ring (varintChildren a (recordChildren a (markChildren a indexed)))

end Quic.AppFrames.ARM64
