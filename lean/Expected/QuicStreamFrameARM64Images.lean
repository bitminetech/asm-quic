import Expected.QuicStreamFrameARM64GateImage
import Expected.QuicStreamFrameARM64PutCall
import Expected.QuicStreamFrameARM64LengthCall
import Expected.QuicStreamFrameARM64ReaderMachine
import Expected.QuicStreamFrameARM64AddCall
import Expected.QuicStreamFrameARM64MarkCall

noncomputable section
namespace Quic.StreamFrame.ARM64
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)

structure Images {os : OS} (a : Invocation os) (ring : Load os.profile) : Prop where
  gate : GateImage a ring
  put : PutImage a
  size : LengthImage a
  reader : ReaderImage a
  add : AddImage a
  mark : MarkImage a

def children {os : OS} {a : Invocation os} {ring : Load os.profile} (_img : Images a ring) :=
  gateChildren a ring (varintChildren a
    (lengthChildren a (readerChildren a (addChildren a (markChildren a)))))

end Quic.StreamFrame.ARM64
