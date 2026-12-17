import Proofs.QuicShellReceiveARM64Length
import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)

theorem afterScratch (g : Geometry .receive (profile os) p)
    (h : LoopState os p s w past i off n u)
    (scratch : MemoryFrame (transient os p) u.mem t.mem) :
    Frame os p s.mem t.mem ∧ Stored os p s t.mem ∧
    Journal p w past off ((model os).reader s) ((model os).reader t) := by
  have fr : Before os p u.mem t.mem := MemoryFrame.weaken scratch (fun _ hit => hit.1)
  have min := h.log.minimum
  have high := h.log.high
  exact ⟨MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hit => .inl hit)),
    h.stored.extend g scratch,h.log.keep (keptBefore g fr high)
      (congrArg some (partWord g fr (d := 16) (by omega)))⟩

structure Prepared (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (loc : Nat) (port : Port) (q : Query) (t : State) : Prop
    extends LoopState os p s w past i off loc t where
  hit : w.sockets[i]? = some fd
  handle : reg t 22 = fd
  ptr : reg t 23 = plus p.list off
  room : off+2112 ≤ p.extent
  params : Arguments (profile os) p port (args t)
    (t.mem.readSized .W32 false) q

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
