import Proofs.QuicStreamTellNotice
import Proofs.QuicStreamTellHandleData

namespace Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.Baseline (Address)

inductive HandleSite where
  | openStream | openConn | dataStream | finStream | resetStream | ackStream

namespace HandleSite

def call : HandleSite → Call
  | .openStream => .openStream
  | .openConn => .openConn
  | .dataStream => .dataStream
  | .finStream => .finStream
  | .resetStream => .resetStream
  | .ackStream => .ackStream

def slot (b : Buffers) : HandleSite → Address
  | .openConn => b.connection
  | _ => b.stream

def field : HandleSite → Address
  | .openConn => 24
  | _ => 16

theorem connIndex (p : Profile) : Call.openConn.index p = connSite p := rfl

end HandleSite

namespace NoticeSite

def handleSite : NoticeSite → HandleSite
  | .opened => .openStream
  | .data => .dataStream
  | .fin => .finStream
  | .reset => .resetStream
  | .ack => .ackStream

theorem handleIndex (j : NoticeSite) (p : Profile) :
    j.handleCall.index p = streamSite p j.index := by cases j <;> rfl

theorem handleKind (j : NoticeSite) : j.handleCall.kind = .streamHandle := by cases j <;> rfl

theorem handleSiteCall (j : NoticeSite) : j.handleSite.call = j.handleCall := by cases j <;> rfl

theorem handleSlot (j : NoticeSite) (b : Buffers) : j.handleSite.slot b = b.stream := by cases j <;> rfl

theorem handleField (j : NoticeSite) : j.handleSite.field = 16 := by cases j <;> rfl

end NoticeSite
end Quic.StreamTell.Registered
