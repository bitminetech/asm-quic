import Proofs.QuicConnTellBranch
import Proofs.QuicConnTellRoom

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)

inductive NoticeSite where
  | opened | failed | closed

namespace NoticeSite

def index : NoticeSite → Fin 3
  | .opened => 0
  | .failed => 1
  | .closed => 2

def roomCall : NoticeSite → Call
  | .opened => .openRoom
  | .failed => .failRoom
  | .closed => .closeRoom

def actionCall : NoticeSite → Call
  | .opened => .openAction
  | .failed => .failAction
  | .closed => .closeAction

def size : NoticeSite → Nat
  | .opened => 216
  | _ => 48

def kind : NoticeSite → Word
  | .opened => 3
  | .failed => 4
  | .closed => 5

theorem siteIndex (j : NoticeSite) (p : Profile) :
    j.roomCall.index p = roomSite p j.index := by cases j <;> rfl

theorem roomKind (j : NoticeSite) : j.roomCall.kind = .room := by cases j <;> rfl

end NoticeSite
end Quic.ConnTell.Registered
