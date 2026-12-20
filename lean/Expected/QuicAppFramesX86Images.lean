import Expected.QuicAppFramesX86IndexCall
import Expected.QuicAppFramesX86GateImage
import Expected.QuicAppFramesX86PutCall
import Expected.QuicAppFramesX86RecordCall
import Expected.QuicAppFramesX86MarkCall
import Expected.QuicAppFramesX86WriterRun
import Expected.QuicAppFramesX86ABI

noncomputable section
namespace Quic.AppFrames.X86_64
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

end Quic.AppFrames.X86_64
