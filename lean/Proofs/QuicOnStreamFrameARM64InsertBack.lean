import Proofs.QuicOnStreamFrameSafe
import Proofs.QuicOnStreamFrameARM64InsertRun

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


theorem insertedBack {m : Bytes} (e : Loaded load a) (k : Inserting a m s)
    {x : SegmentAdd.Input} {ms : List SegmentAdd.Move} (d : Inserted a s t x ms)
    (kept : Quic.SegmentAdd.ARM64.Framed (segmentInvoke a s x) t) :
    Epilogue a (bytes t.mem) t ∧ t.pc = a.b.segmentResume os.profile ∧
      wordAt (bytes t.mem) a.b.output = BitVec.ofNat 64 x.output.error ∧
      wordAt (bytes t.mem) (a.b.output+8) = selected a.input := by
  have later : Kept os.profile a.b (bytes s.mem) (bytes t.mem) := by
    cases os <;> exact d.preserve
  have h := later.after e.geometry
  refine ⟨?_,d.abi.1,segmentError (b := a.b) os.profile x d.result.error,(later.slot e.geometry).trans k.slot⟩
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a) os]
    exact Nat.le_add_right _ _
  have abi := d.abi

  have frame : Framed a t := by
    apply k.frame.extend

    refine ⟨?_,kept.perm,kept.readable⟩
    intro v away
    cases os <;> exact MemoryFrame.outside kept v (fun bad => away (e.geometry.segmentWrites bad))
  have sp : s.sp = frameBase (buffers a) := k.sp.trans (child_stack a).symm
  have keep := abi.2.2.2.2.2.2.1
  exact ⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.1.trans k.vector,
    abi.2.2.2.2.1.trans k.thread,abi.2.2.2.2.2.1.trans k.fpsr,
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,abi.2.1.trans sp⟩

end Quic.OnStreamFrame.ARM64
