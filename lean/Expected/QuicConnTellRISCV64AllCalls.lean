import Expected.QuicConnTellAllLog
import Expected.QuicConnTellRISCV64RoomImage
import Expected.QuicConnTellRISCV64ActionImage
import Expected.QuicConnTellRISCV64ConnImage
import Expected.QuicConnTellRISCV64LookupImage
import Expected.QuicConnTellRISCV64CopyImage
import Expected.QuicConnTellRISCV64RoomCall
import Expected.QuicConnTellRISCV64ActionCall
import Expected.QuicConnTellRISCV64ConnCall
import Expected.QuicConnTellRISCV64CopyCall
import Expected.QuicConnTellRISCV64LookupCall
import Expected.QuicConnTellRISCV64VisitCall

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.ConnTell.Registered
open Quic.RISCV64.LinuxRAM


def allCalls (a : Invocation) (z : VisitLinks .linuxRV) :=
  roomChildren a (actionChildren a (connChildren a (copyChildren a
    (lookupChildren a (visitChildren a z (bottom RAMMachine))))))

structure Images (a : Invocation) (z : VisitLinks .linuxRV) where
  room : RoomImage a
  action : ActionImage a
  handle : ConnImage a
  copy : CopyImage a
  lookup : LookupImage a
  visit : VisitImage a z

end Quic.ConnTell.RISCV64
