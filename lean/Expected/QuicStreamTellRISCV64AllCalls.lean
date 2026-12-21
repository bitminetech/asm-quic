import Expected.QuicStreamTellRISCV64CopyImage
import Expected.QuicStreamTellRISCV64RoomImage
import Expected.QuicStreamTellRISCV64ActionImage
import Expected.QuicStreamTellRISCV64StreamImage
import Expected.QuicStreamTellRISCV64ConnImage
import Expected.QuicStreamTellAllLog
import Expected.QuicStreamTellRISCV64RoomCall
import Expected.QuicStreamTellRISCV64ActionCall
import Expected.QuicStreamTellRISCV64StreamCall
import Expected.QuicStreamTellRISCV64ConnCall
import Expected.QuicStreamTellRISCV64CopyCall
import Expected.QuicStreamTellRISCV64HeapCall
import Expected.QuicStreamTellRISCV64CreditCall
import Expected.QuicStreamTellRISCV64ReleaseCall

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)


abbrev tailCalls (a : Invocation) (deps : Dependencies .linuxRV) :=
  creditChildren a (releaseChildren a deps (noChild RAMMachine))

abbrev postCalls (a : Invocation) (deps : Dependencies .linuxRV) :=
  copyChildren a (heapChildren a (tailCalls a deps))

def allCalls (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV) :=
  roomChildren a (actionChildren a (streamChildren a inner (connChildren a (postCalls a deps))))

structure Images (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV) : Prop where
  room : RoomImage a
  action : ActionImage a
  stream : StreamImage a inner
  connection : ConnImage a
  copy : CopyImage a
  heap : HeapImage a
  credit : CreditImage a
  release : ReleaseImage a deps

end Quic.StreamTell.RISCV64
