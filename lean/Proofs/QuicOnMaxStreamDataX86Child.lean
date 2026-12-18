import Proofs.QuicOnMaxStreamDataX86Grant
import Proofs.QuicOnMaxStreamDataAfter
import Proofs.QuicPeerStreamX86Complete


namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def peerLog (a : Invocation os) := Quic.PeerStream.X86_64.history (template a)

def result (a : Invocation os) := PeerStream.Registered.expected a.input.peer

structure Resolved (a : Invocation os) (t : Cpu) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view (bytes t.mem) a.b.state) (result a).arena
  code : wordAt (bytes t.mem) a.b.output = BitVec.ofNat 64 (result a).error
  offset : wordAt (bytes t.mem) (a.b.output+8) = BitVec.ofNat 64 (result a).offset

theorem child (e : Loaded load a) (lease : Lease a) (k : Looking a s) :
    ∃ t m, Route engine os.profile a.b (children a) [.peer (peerLog a)] s t ∧
      PeerStream.Registered.cost (peerLog a) ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
        9*a.input.peer.layout.count + 192 ∧
      Quic.PeerStream.X86_64.Done 0 (nested e k) m t ∧ Resolved a t := by
  obtain ⟨loaded,look,new⟩ := ready e lease k
  obtain ⟨t,m,path,bound,done,same,code,offset⟩ := Quic.PeerStream.X86_64.finished loaded look new
  have log : Quic.PeerStream.X86_64.history (nested e k) = peerLog a :=
    Quic.PeerStream.X86_64.history_public (a := nested e k) (d := template a) (borrowPublic k.view e.geometry a.input)
  have out := borrowOutcome k.view e.geometry a.input
  have run : (Quic.PeerStream.X86_64.children (nested e k)).run = (Quic.PeerStream.X86_64.children (template a)).run := rfl
  obtain ⟨first,unique⟩ := path.complete (peerGeometry e.geometry e.located).separate
    Quic.PeerStream.X86_64.deterministic (congrArg some done.pc)
  refine ⟨t,m,?_,?_,done,same.trans out.arena,
    code.trans (congrArg (BitVec.ofNat 64) out.error),
    offset.trans (congrArg (BitVec.ofNat 64) out.offset)⟩
  · apply Route.call .peer (congrArg some k.pc) (switch run first)
    · exact ⟨Quic.PeerStream.X86_64.verified os,borrow k.view e.geometry a.input,
        Quic.PeerStream.X86_64.history (nested e k),congrArg Observation.peer log.symm,path,loaded,look,new⟩
    · exact fun u h => unique u (switch run.symm h)
  · rw [← log]
    exact bound

end Quic.OnMaxStreamData.X86_64
