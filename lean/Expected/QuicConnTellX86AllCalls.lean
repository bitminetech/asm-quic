import Expected.QuicConnTellAllLog
import Expected.QuicConnTellX86RoomImage
import Expected.QuicConnTellX86ActionImage
import Expected.QuicConnTellX86ConnImage
import Expected.QuicConnTellX86LookupImage
import Expected.QuicConnTellX86RoomCall
import Expected.QuicConnTellX86ActionCall
import Expected.QuicConnTellX86ConnCall
import Expected.QuicConnTellX86CopyCall
import Expected.QuicConnTellX86LookupCall
import Expected.QuicConnTellX86VisitCall

noncomputable section
namespace Quic.ConnTell.X86_64
open Quic.ConnTell.Registered
open X86
variable {os : OS}

def allCalls (a : Invocation os) (z : VisitLinks os.profile) :=
  roomChildren a (actionChildren a (connChildren a (copyChildren a
    (lookupChildren a (visitChildren a z (bottom Cpu))))))

structure Images (a : Invocation os) (z : VisitLinks os.profile) where
  room : RoomImage a
  action : ActionImage a
  handle : ConnImage a
  copy : CopyImage a
  lookup : LookupImage a
  visit : VisitImage a z

end Quic.ConnTell.X86_64
