import Proofs.QuicOnStreamFrameSafe
import Proofs.QuicOnStreamFrameRISCV64InsertRun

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


theorem insertedBack {m : Bytes} (e : Loaded load a) (k : Inserting a m s)
    {x : SegmentAdd.Input} {ms : List SegmentAdd.Move} (d : Inserted a s t x ms)
    (kept : Quic.SegmentAdd.RISCV64.Framed (segmentInvoke a s x) t) :
    Epilogue a (bytes a t) t ∧ t.regs.get? .PC = some (a.b.segmentResume .linuxRV) ∧
      wordAt (bytes a t) a.b.output = BitVec.ofNat 64 x.output.error ∧
      wordAt (bytes a t) (a.b.output+8) = selected a.input := by
  have later : Kept .linuxRV a.b (bytes a s) (bytes a t) := by
    exact d.preserve
  have h := later.after e.geometry
  refine ⟨?_,d.abi.1,segmentError (b := a.b) .linuxRV x d.result.error,(later.slot e.geometry).trans k.slot⟩
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a)]
    exact Nat.le_add_right _ _
  have abi := d.abi

  have f := k.frame.1
  have frame : Framed a t := by
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.2.2.1 i (.inl hi)),
      fun i hi => abi.2.2.2 i (f.retains i hi)⟩,?_⟩
    · intro j hj
      apply (f.regs j hj).trans
      apply abi.2.1
      rintro (tmp|rfl|rfl)
      · exact hj (.inl (.inl tmp))
      · exact hj (.inl (by simp [volatileReg]))
      · exact hj (.inl (by simp [volatileReg]))
    · intro v away
      exact (h v ⟨away.1,away.2.1,fun st => away.2.2 (submem e.geometry.innerScratch st)⟩).trans
        (k.frame.2 v away)
  refine ⟨frame,fun _ _ => rfl,spill,?_⟩
  change t.regs.get? .x2 = some (frameBase (buffers a))
  rw [← abi.2.1 _ (by simp [SegmentAdd.RISCV64.volatileReg,ScratchRegister]),child_stack a]
  exact k.sp

end Quic.OnStreamFrame.RISCV64
