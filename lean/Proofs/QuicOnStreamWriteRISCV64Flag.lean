import Proofs.QuicOnStreamWriteRISCV64Lookup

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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg9 {v : Address} (h : HasWord s 9 v) : reg s .x9 = v := by
  change s.regs.get? .x9 = some v at h
  simp [reg,h]

open Quic.HeapFree.RISCV64 (Condition)

theorem locator_cell (e : Loaded load a) :
    Cell .linuxRV a.b (frameBase a.b + 80) := by
  have eq : frameBase a.b + 80 = a.b.locator .linuxRV := by rfl
  rw [eq]
  exact ⟨Geometry.inStack e.geometry.outputFit,e.geometry.outputFit,
    subvalid e.geometry.scratch e.geometry.outputFit,e.geometry.locator.2.2⟩

theorem locator_addr (b : Buffers) :
    b.locator .linuxRV = frameBase b + 80 := by rfl

end Quic.OnStreamWrite.RISCV64
