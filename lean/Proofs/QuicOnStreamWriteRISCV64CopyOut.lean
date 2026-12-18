import Proofs.QuicOnStreamWriteRISCV64CopyExec

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def copyArena (a : Invocation) := placed a.b (original a) a.x.copied

theorem CopyDone.control (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) (h : CopyDone a s t) :
    Control a (copyArena a) t ∧ Active a t ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) ∧
    t.regs.get? .PC = some (address (buffers a).entry 158) := by
  have grant := e.geometry.copyGrant e.input room more
  obtain ⟨view,same⟩ := h.memory.result e.geometry e.input k.held.view grant
  have spill := carry_stack e _ k.held (t := t) same
  obtain ⟨raw,⟨_,_,pc⟩,_⟩ := h.witness
  rw [← copy_ret e] at pc
  have frame : Framed a t :=
    ⟨k.held.frame.1.trans h.frame,fun v away =>
      (h.memory.outside grant v away.1).trans (k.held.frame.2 v away)⟩
  refine ⟨⟨frame,view,spill,?_,?_,?_⟩,⟨?_,?_⟩,?_,pc⟩
  · change t.regs.get? .x2 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.sp
  · change t.regs.get? .x9 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.state
  · change t.regs.get? .x21 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.held.event
  · change t.regs.get? .x18 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.active.ptr
  · change t.regs.get? .x22 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.active.count
  · change t.regs.get? .x19 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.offset

end Quic.OnStreamWrite.RISCV64
