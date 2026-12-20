import Expected.QuicStreamFrameX86GateImage
import Expected.QuicStreamFrameX86PutCall
import Expected.QuicStreamFrameX86LengthCall
import Expected.QuicStreamFrameX86ReaderMachine
import Expected.QuicStreamFrameX86AddCall
import Expected.QuicStreamFrameX86MarkCall

noncomputable section
namespace Quic.StreamFrame.X86_64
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

end Quic.StreamFrame.X86_64
