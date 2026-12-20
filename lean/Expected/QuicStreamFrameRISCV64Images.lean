import Expected.QuicStreamFrameRISCV64GateImage
import Expected.QuicStreamFrameRISCV64PutCall
import Expected.QuicStreamFrameRISCV64LengthCall
import Expected.QuicStreamFrameRISCV64ReaderMachine
import Expected.QuicStreamFrameRISCV64AddCall
import Expected.QuicStreamFrameRISCV64MarkCall

noncomputable section
namespace Quic.StreamFrame.RISCV64
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)

structure Images (a : Invocation) (ring : Load .linuxRV) where
  gate : GateImage a ring
  put : PutImage a
  size : LengthImage a
  reader : ReaderImage a
  add : AddImage a
  mark : MarkImage a

def children {a : Invocation} {ring : Load .linuxRV} (img : Images a ring) :=
  gateChildren a ring (varintChildren a img.put
    (lengthChildren a (readerChildren a (addChildren a (markChildren a)))))

end Quic.StreamFrame.RISCV64
