import Proofs.QuicSegmentAddARM64Complete
import Proofs.QuicOnStreamFrameSwitch
import Proofs.QuicOnStreamFrameARM64SegmentReady

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def segmentTrace (os : OS) (b : Buffers) (q : SegmentAdd.Request) (ms : List SegmentAdd.Move) :=
  Quic.SegmentAdd.ARM64.trace (segmentOS os) (b.segment os.profile) q ms

abbrev Inserted (a : Invocation os) (s t : State) (x : SegmentAdd.Input) (ms : List SegmentAdd.Move) :=
  SegmentAdd.Registered.Completed (Quic.SegmentAdd.ARM64.machine (segmentOS os)) (segmentInvoke a s x) t
    (segmentTrace os a.b x.request ms)

theorem insertRun {m : Bytes} (e : Loaded load a) (lease : SegmentLease a)
    (o : Owned a.input) (k : Inserting a m s)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (take : Inserts o) (h : CheckedLimits a.input m)
    {ms : List SegmentAdd.Move} (plan : SegmentAdd.Plan (segmentInput o) ms) :
    ∃ t, Route engine os.profile a.b (children a)
      [.segment (segmentTrace os a.b (segmentInput o).request ms)] s t ∧
      Inserted a s t (segmentInput o) ms ∧ Quic.SegmentAdd.ARM64.Framed (segmentInvoke a s (segmentInput o)) t := by
  have entry := segmentReady e lease o k nz small ok take h
  obtain ⟨t,result,frame⟩ := Quic.SegmentAdd.ARM64.totalFramed entry plan
  have first := result.route.complete entry.geometry.separate Quic.SegmentAdd.ARM64.deterministic result.stop
  refine ⟨t,?_,result,frame⟩
  apply Route.call .segment (congrArg some k.pc)
  · exact ⟨segmentInput o,first.1⟩
  · exact ⟨Quic.SegmentAdd.ARM64.verified (segmentOS os),segmentInput o,_,rfl,entry,result.route⟩
  · intro u hu
    obtain ⟨x,ran⟩ := (show segmentRun a s u from hu)
    apply first.2
    exact segmentSwitch (c := Quic.SegmentAdd.ARM64.children (segmentInvoke a s x)) rfl ran

end Quic.OnStreamFrame.ARM64
