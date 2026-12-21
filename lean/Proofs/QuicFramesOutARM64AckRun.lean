import Proofs.QuicFramesOutARM64AckEntry

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.StreamAdvance.ARM64 (MemoryFrame)

variable {f : AckFrame.Interval} {rs : List AckFrame.Interval}

noncomputable def ackHistory (os : OS) (b : Buffers) {x : AckFrame.Input} (hv : AckFrame.Valid x) : AckLog :=
  AckFrame.ARM64.history os.profile (ackBuffers os.profile b (b.entry+212)) hv

theorem ackHistoryBound (os : OS) (b : Buffers) {x : AckFrame.Input} (hv : AckFrame.Valid x) :
    AckFrame.Registered.cost AckFrame.ARM64.charge (ackHistory os b hv) ≤ 4096 :=
  AckFrame.ARM64.bounded os.profile (ackBuffers os.profile b (b.entry+212)) hv

structure AckEvidence (a : Invocation os) (z : AckImage a) (s t : Arm64.State) (x : AckFrame.Input) : Prop where
  frame : AckFrame.ARM64.Framed (ackInvocation a z.calls s) t
  abi : AckFrame.ARM64.restores (ackInvocation a z.calls s) t
  report : AckFrame.Registered.outcome (ackBuffers os.profile a.b (a.b.entry+212))
    (bytes s.mem) (bytes t.mem) x

theorem AtAck.run (h : AtAck a s) (e : Loaded l a) (z : AckImage a)
    (rest : Children Arm64.State) (shape : a.b.ranges = f::rs) :
    ∃ t, Route engine os.profile a.b (pendingChildren a (ackChildren a z rest))
      [.nested .ack (.inr (.inl (ackHistory os a.b (e.geometry.ranges f rs shape))))] s t ∧
        AckEvidence a z s t (ackJob a.b f rs) := by
  have entry := h.entry e z
  have fields := h.inputs e shape
  let env := h.env e z
  obtain ⟨t,done⟩ := AckFrame.ARM64.executeFrame entry env fields
  obtain ⟨_,saved⟩ := done.saved
  obtain ⟨raw,unique⟩ := done.returned entry
  refine ⟨t,?_,saved.frame,saved.abi,done.reported⟩
  refine Route.call .ack (Call.ack.present os.profile) (congrArg some h.pc) raw ?_ unique
  exact ⟨env,ackJob a.b f rs,⟨entry,fields⟩,done.walk,ackHistoryBound os a.b fields.valid⟩

end Quic.FramesOut.ARM64
