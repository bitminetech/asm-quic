import Expected.QuicStreamTellARM64RoomImage
import Expected.QuicStreamTellARM64ActionImage
import Expected.QuicStreamTellARM64StreamImage
import Expected.QuicStreamTellARM64ConnImage
import Expected.QuicStreamTellAllLog
import Expected.QuicStreamTellARM64RoomCall
import Expected.QuicStreamTellARM64ActionCall
import Expected.QuicStreamTellARM64StreamCall
import Expected.QuicStreamTellARM64ConnCall
import Expected.QuicStreamTellARM64CopyCall
import Expected.QuicStreamTellARM64HeapCall
import Expected.QuicStreamTellARM64CreditCall
import Expected.QuicStreamTellARM64ReleaseCall

namespace Quic.StreamTell.ARM64

open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)

variable {os : OS}

abbrev tailCalls (a : Invocation os) (deps : Dependencies os.profile) :=
  creditChildren a (releaseChildren a deps (noChild Arm64.State))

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

end Quic.StreamTell.ARM64
