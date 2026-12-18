import Proofs.QuicSegmentAddRISCV64Complete
import Proofs.QuicOnStreamFrameSwitch
import Proofs.QuicOnStreamFrameRISCV64SegmentReady

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def segmentTrace (b : Buffers) (q : SegmentAdd.Request) (ms : List SegmentAdd.Move) :=
  Quic.SegmentAdd.RISCV64.trace (b.segment .linuxRV) q ms

abbrev Inserted (a : Invocation) (s t : RAMMachine) (x : SegmentAdd.Input) (ms : List SegmentAdd.Move) :=
  SegmentAdd.Registered.Completed (Quic.SegmentAdd.RISCV64.machine) (segmentInvoke a s x) t
    (segmentTrace a.b x.request ms)

theorem insertRun {m : Bytes} (e : Loaded load a) (lease : SegmentLease a)
    (o : Owned a.input) (k : Inserting a m s)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (take : Inserts o) (h : CheckedLimits a.input m)
    {ms : List SegmentAdd.Move} (plan : SegmentAdd.Plan (segmentInput o) ms) :
    ∃ t, Route engine .linuxRV a.b (children a)
      [.segment (segmentTrace a.b (segmentInput o).request ms)] s t ∧
      Inserted a s t (segmentInput o) ms ∧ Quic.SegmentAdd.RISCV64.Framed (segmentInvoke a s (segmentInput o)) t := by
  have entry := segmentReady e lease o k nz small ok take h
  obtain ⟨t,result,frame⟩ := Quic.SegmentAdd.RISCV64.totalFramed entry plan
  have first := result.route.complete entry.geometry.separate Quic.SegmentAdd.RISCV64.deterministic result.stop
  refine ⟨t,?_,result,frame⟩
  apply Route.call .segment k.pc
  · exact ⟨segmentInput o,first.1⟩
  · exact ⟨Quic.SegmentAdd.RISCV64.verified,segmentInput o,_,rfl,entry,result.route⟩
  · intro u hu
    obtain ⟨x,ran⟩ := (show segmentRun a s u from hu)
    apply first.2
    exact segmentSwitch (c := Quic.SegmentAdd.RISCV64.children (segmentInvoke a s x)) rfl ran

end Quic.OnStreamFrame.RISCV64
