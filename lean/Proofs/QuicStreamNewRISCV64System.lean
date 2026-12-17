import Proofs.QuicStreamNewRISCV64Certificate

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem control_after (k : AllocCall a s) (f : ResidentFrame a.footprint s t) :
    CallFrame a t ∧ HasWord t 2 (frameBase (buffers a)) ∧ HasWord t 25 (buffers a).state ∧
      HasWord t 8 (buffers a).offset ∧ HasWord t 20 (ptr (buffers a) a.input.layout.base.table) := by
  refine ⟨k.frame.1.trans f,?_,?_,?_,?_⟩
  · exact (f.regs .x2 (by simp [ScratchRegister])).symm.trans k.sp
  · exact (f.regs .x25 (by simp [ScratchRegister])).symm.trans k.state
  · exact (f.regs .x8 (by simp [ScratchRegister])).symm.trans k.req
  · exact (f.regs .x20 (by simp [ScratchRegister])).symm.trans k.base

end Quic.StreamNew.RISCV64
