import Proofs.QuicFramesOutRISCV64AckEntry

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {f : AckFrame.Interval} {rs : List AckFrame.Interval}

noncomputable def ackHistory (b : Buffers) {x : AckFrame.Input} (hv : AckFrame.Valid x) : AckLog :=
  AckFrame.RISCV64.history (ackBuffers .linuxRV b (b.entry+170)) hv

theorem ackHistoryBound (b : Buffers) {x : AckFrame.Input} (hv : AckFrame.Valid x) :
    AckFrame.Registered.cost AckFrame.RISCV64.charge (ackHistory b hv) ≤ 4096 :=
  AckFrame.RISCV64.bounded (ackBuffers .linuxRV b (b.entry+170)) hv

structure AckEvidence (a : Invocation) (z : AckImage a) (s t : RAMMachine) (x : AckFrame.Input) : Prop where
  frame : AckFrame.RISCV64.Framed (ackGuest a z s) t
  abi : AckFrame.RISCV64.restores (ackGuest a z s) t
  report : AckFrame.Registered.outcome (ackBuffers .linuxRV a.b (a.b.entry+170))
    (bytes a s) (bytes a t) x

theorem AtAck.run (h : AtAck a s) (e : Loaded l a) (z : AckImage a)
    (rest : Children RAMMachine) (shape : a.b.ranges = f::rs) :
    ∃ t, Route engine .linuxRV a.b (pendingChildren a (ackChildren a z rest))
      [.nested .ack (.inr (.inl (ackHistory a.b (e.geometry.ranges f rs shape))))] s t ∧
        AckEvidence a z s t (ackJob a.b f rs) := by
  have entry := h.entry e z
  have fields := h.inputs e shape
  let env := h.env z
  obtain ⟨t,done⟩ := AckFrame.RISCV64.executeFrame entry env fields
  obtain ⟨_,saved⟩ := done.saved
  obtain ⟨raw,unique⟩ := done.returned entry
  refine ⟨t,?_,saved.frame,saved.abi,done.reported⟩
  refine Route.call .ack (Call.ack.present .linuxRV) h.pc raw ?_ unique
  exact ⟨env,ackJob a.b f rs,rfl,⟨entry,fields⟩,done.walk,ackHistoryBound a.b fields.valid⟩

end Quic.FramesOut.RISCV64
