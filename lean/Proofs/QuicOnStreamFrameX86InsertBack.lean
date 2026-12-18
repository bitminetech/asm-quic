import Proofs.QuicOnStreamFrameSafe
import Proofs.QuicOnStreamFrameX86InsertRun

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem insertedBack {m : Bytes} (e : Loaded load a) (k : Inserting a m s)
    {x : SegmentAdd.Input} {ms : List SegmentAdd.Move} (d : Inserted a s t x ms)
    (kept : Quic.SegmentAdd.X86_64.Framed (segmentInvoke a s x) t) :
    Epilogue a (bytes t.mem) t ∧ t.rip = a.b.segmentResume os.profile ∧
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
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 40 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 88 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (40 : Address).toNat = 40 by rfl]
      omega
    rw [above,frame_eq _ os]
    unfold buffers
    omega
  have abi := d.abi

  have frame : Framed a t := by
    apply k.frame.extend

    intro v away
    cases os <;> exact kept v (fun bad => away (e.geometry.segmentWrites bad))
  have stack : s.regs.rsp + 8 = frameBase (buffers a) := by
    rw [k.sp,← child_stack a,BitVec.sub_add_cancel]
  exact ⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.2.trans k.ambient,abi.2.1.trans stack⟩

end Quic.OnStreamFrame.X86_64
