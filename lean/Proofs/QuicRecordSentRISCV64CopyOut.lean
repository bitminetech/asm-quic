import Proofs.QuicRecordSentRISCV64CopyExec

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def copyArena (a : Invocation) := placed a.b (original a) a.x.copied

theorem CopyDone.control (e : Loaded load a) (k : CopyReady a s) (h : CopyDone a s t) :
    Control a (copyArena a) t ∧ HasWord t 20 (BitVec.ofNat 64 a.x.flags) ∧
    t.regs.get? .PC = some (address (buffers a).entry 152) := by
  have grant := e.geometry.copyGrant e.input
  obtain ⟨view,same⟩ := h.memory.result e.geometry e.input k.held.view grant
  have spill := k.held.spill.keep fun i hi => same _ (save_cell e i hi).read
  obtain ⟨raw,⟨_,_,pc⟩,_⟩ := h.witness
  rw [← copy_ret e] at pc
  have frame : Framed a t :=
    ⟨k.held.frame.1.trans h.frame,fun v away =>
      (h.memory.outside grant v away.1).trans (k.held.frame.2 v away)⟩
  refine ⟨⟨frame,view,spill,?_,?_,?_,?_⟩,?_,pc⟩
  · change t.regs.get? .x2 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.sp
  · change t.regs.get? .x9 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.state
  · change t.regs.get? .x18 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.request
  · change t.regs.get? .x19 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.conn
  · change t.regs.get? .x20 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.flags

end Quic.RecordSent.RISCV64
