import Proofs.QuicOnMaxStreamDataRISCV64Grant
import Proofs.QuicOnMaxStreamDataAfter
import Proofs.QuicPeerStreamRISCV64Complete


noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def peerLog (a : Invocation) := Quic.PeerStream.RISCV64.history (template a)

def result (a : Invocation) := PeerStream.Registered.expected a.input.peer

structure Resolved (a : Invocation) (t : RAMMachine) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view (bytes a t) a.b.state) (result a).arena
  code : wordAt (bytes a t) a.b.output = BitVec.ofNat 64 (result a).error
  offset : wordAt (bytes a t) (a.b.output+8) = BitVec.ofNat 64 (result a).offset

theorem child (e : Loaded load a) (lease : Lease a) (k : Looking a s) :
    ∃ t m, Route engine .linuxRV a.b (children a) [.peer (peerLog a)] s t ∧
      PeerStream.Registered.cost (peerLog a) ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
        9*a.input.peer.layout.count + 192 ∧
      Quic.PeerStream.RISCV64.Done 0 (nested e k) m t ∧ Resolved a t := by
  obtain ⟨loaded,look,new⟩ := ready e lease k
  obtain ⟨t,m,path,bound,done,same,code,offset⟩ := Quic.PeerStream.RISCV64.finished loaded look new
  have log : Quic.PeerStream.RISCV64.history (nested e k) = peerLog a :=
    Quic.PeerStream.RISCV64.history_public (a := nested e k) (d := template a) (borrowPublic k.view e.geometry a.input)
  have out := borrowOutcome k.view e.geometry a.input
  have run : (Quic.PeerStream.RISCV64.children (nested e k)).run = (Quic.PeerStream.RISCV64.children (template a)).run := rfl
  obtain ⟨first,unique⟩ := path.complete (peerGeometry e.geometry e.located).separate
    Quic.PeerStream.RISCV64.deterministic (done.pc)
  refine ⟨t,m,?_,?_,done,same.trans out.arena,
    code.trans (congrArg (BitVec.ofNat 64) out.error),
    offset.trans (congrArg (BitVec.ofNat 64) out.offset)⟩
  · apply Route.call .peer (k.pc) (switch run first)
    · exact ⟨Quic.PeerStream.RISCV64.verified,borrow k.view e.geometry a.input,
        Quic.PeerStream.RISCV64.history (nested e k),congrArg Observation.peer log.symm,path,loaded,look,new⟩
    · exact fun u h => unique u (switch run.symm h)
  · rw [← log]
    exact bound

end Quic.OnMaxStreamData.RISCV64
