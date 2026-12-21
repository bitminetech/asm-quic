import Expected.QuicConnTellAllLog
import Expected.QuicConnTellARM64RoomImage
import Expected.QuicConnTellARM64ActionImage
import Expected.QuicConnTellARM64ConnImage
import Expected.QuicConnTellARM64LookupImage
import Expected.QuicConnTellARM64RoomCall
import Expected.QuicConnTellARM64ActionCall
import Expected.QuicConnTellARM64ConnCall
import Expected.QuicConnTellARM64CopyCall
import Expected.QuicConnTellARM64LookupCall
import Expected.QuicConnTellARM64VisitCall

noncomputable section
namespace Quic.ConnTell.ARM64
open Quic.ConnTell.Registered

variable {os : OS}

def allCalls (a : Invocation os) (z : VisitLinks os.profile) :=
  roomChildren a (actionChildren a (connChildren a (copyChildren a
    (lookupChildren a (visitChildren a z (bottom Arm64.State))))))

structure Images (a : Invocation os) (z : VisitLinks os.profile) where
  room : RoomImage a
  action : ActionImage a
  handle : ConnImage a
  copy : CopyImage a
  lookup : LookupImage a
  visit : VisitImage a z

end Quic.ConnTell.ARM64
