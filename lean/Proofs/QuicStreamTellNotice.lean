import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellRoom

namespace Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)

inductive NoticeSite where
  | opened | data | fin | reset | ack

namespace NoticeSite

def index : NoticeSite → Fin 5
  | .opened => 0
  | .data => 1
  | .fin => 2
  | .reset => 3
  | .ack => 4

def roomCall : NoticeSite → Call
  | .opened => .openRoom
  | .data => .dataRoom
  | .fin => .finRoom
  | .reset => .resetRoom
  | .ack => .ackRoom

def actionCall : NoticeSite → Call
  | .opened => .openAction
  | .data => .dataAction
  | .fin => .finAction
  | .reset => .resetAction
  | .ack => .ackAction

def handleCall : NoticeSite → Call
  | .opened => .openStream
  | .data => .dataStream
  | .fin => .finStream
  | .reset => .resetStream
  | .ack => .ackStream

theorem siteIndex (j : NoticeSite) (p : Profile) :
    j.roomCall.index p = roomSite p j.index := by cases j <;> rfl

theorem roomKind (j : NoticeSite) : j.roomCall.kind = .room := by cases j <;> rfl

end NoticeSite
end Quic.StreamTell.Registered
