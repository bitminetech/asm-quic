import Expected.QuicStreamTellX86RoomImage
import Expected.QuicStreamTellX86ActionImage
import Expected.QuicStreamTellX86StreamImage
import Expected.QuicStreamTellX86ConnImage
import Expected.QuicStreamTellAllLog
import Expected.QuicStreamTellX86RoomCall
import Expected.QuicStreamTellX86ActionCall
import Expected.QuicStreamTellX86StreamCall
import Expected.QuicStreamTellX86ConnCall
import Expected.QuicStreamTellX86CopyCall
import Expected.QuicStreamTellX86HeapCall
import Expected.QuicStreamTellX86CreditCall
import Expected.QuicStreamTellX86ReleaseCall

namespace Quic.StreamTell.X86_64
open X86
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)

variable {os : OS}

abbrev tailCalls (a : Invocation os) (deps : Dependencies os.profile) :=
  creditChildren a (releaseChildren a deps (noChild Cpu))

abbrev postCalls (a : Invocation os) (deps : Dependencies os.profile) :=
  copyChildren a (heapChildren a (tailCalls a deps))

def allCalls (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) :=
  roomChildren a (actionChildren a (streamChildren a inner (connChildren a (postCalls a deps))))

structure Images (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) : Prop where
  room : RoomImage a
  action : ActionImage a
  stream : StreamImage a inner
  connection : ConnImage a
  copy : CopyImage a
  heap : HeapImage a
  credit : CreditImage a
  release : ReleaseImage a deps

end Quic.StreamTell.X86_64
