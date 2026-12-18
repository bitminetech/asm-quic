import Proofs.QuicSegmentAddRISCV64Stage


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load .linuxRV} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap .linuxRV).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 132 + sign_extend (m := 64) (-42244 : BitVec 21) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-42112) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

structure InCall (a : Invocation) (s : RAMMachine) (m : Bytes) (g : Gap) : Prop where
  ready : AllocReady a s
  stage : Staged .linuxRV a.b (bytes a s) m g
  bank : Bank a (bytes a s)
  locals : Locals a s g
  out : HasWord s 9 a.b.outcome
  state : HasWord s 25 (a.b.state)
  limit : HasWord s 21 (BitVec.ofNat 64 a.x.request.stop)
  position : HasWord s 19 (BitVec.ofNat 64 g.start)
  source : HasWord s 20 (a.b.data + BitVec.ofNat 64 (a.x.request.source g.start))
  link : HasWord s 22 (a.b.state + BitVec.ofNat 64 (g.link))

end Quic.SegmentAdd.RISCV64
