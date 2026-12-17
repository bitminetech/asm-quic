import Proofs.QuicShellBindPlain

namespace Quic.ShellUDP.Bind
open Quic.ShellBind (Report Input Replies)
open Quic.ShellSockaddr (OS)
open Quic.Baseline

def emptyReport : Report := ⟨-1,0,0,0⟩

def started (os : OS) : Report := ⟨-1,0,0,if os = .windows then 1 else 0⟩

structure Draft (p : Key) (src cur : Reader) (r : Report) : Prop where
  context : ContextSame p src cur
  pending : cur.word p.list = some (-1)
  handle : cur.word (p.list+8) = some r.handle
  close : cur.word (p.list+16) = some r.close
  cleanup : cur.word (p.list+24) = some r.cleanup
  acquired : cur.word (p.list+32) = some r.started

theorem Draft.publish {p : Key} {s t : Reader} {r : Report} (h : Draft p s t r)
    (active : List Word) : Published p s t ⟨0,active,.error r⟩ :=
  ⟨h.context,h.pending,h.handle,h.close,h.cleanup,h.acquired⟩

end Quic.ShellUDP.Bind
