import Proofs.QuicOnStreamWriteRISCV64Allocate
import Proofs.QuicOnStreamWritePlacement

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

def allocatedArena (a : Invocation) :=
  placed a.b (original a) (a.x.allocation.after a.x.arena)

theorem Allocated.control (e : Loaded load a) (k : AllocReady a s) (h : Allocated a s t)
    (nz : a.x.offset ≠ 0) :
    Control a (allocatedArena a) t ∧ Active a t ∧
    wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧
    wordAt (bytes a t) (a.b.output .linuxRV) = BitVec.ofNat 64 a.x.chunk ∧
    t.regs.get? .PC = some (address (buffers a).entry 124) := by
  have mem : AfterAllocation .linuxRV a.b (bytes a s) (bytes a t) := h.memory
  obtain ⟨view,amt⟩ := mem.result e.geometry e.input k.held.view nz k.amount
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt .linuxRV = 104 := by rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    intro j hj
    have savedPos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 10 at hj
    exact (mem.stack e.geometry cell.read (by unfold buffers at *; omega)).trans (k.held.spill j hj)
  have slot : wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset := by
    have idx := e.geometry.locator.2.1
    have atSlot : locatorAt .linuxRV = 80 := by rfl
    exact (mem.stack e.geometry (Geometry.inStack e.geometry.locator.1) (by omega)).trans k.slot
  have frame : Framed a t := by
    exact ⟨k.held.frame.1.trans h.frame,fun v away =>
      (mem.outside e.geometry away).trans (k.held.frame.2 v away)⟩
  refine ⟨?_,?_,slot,amt,?_⟩
  · refine ⟨frame,view,spill,?_,?_,?_⟩
    · change t.regs.get? .x2 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.held.sp
    · change t.regs.get? .x9 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.held.state
    · change t.regs.get? .x21 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.held.event
  · refine ⟨?_,?_⟩
    · change t.regs.get? .x18 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.active.ptr
    · change t.regs.get? .x22 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.active.count
  · obtain ⟨d,_,_,_,_,_,pc⟩ := h.witness
    have ret := (return_sites e.link e.located e.incoming.1).2.1
    rw [← ret] at pc
    exact pc

end Quic.OnStreamWrite.RISCV64
