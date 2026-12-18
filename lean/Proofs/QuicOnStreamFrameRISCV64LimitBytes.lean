import Proofs.QuicOnStreamFrameRISCV64LimitChild
import Proofs.QuicOnStreamFrameLimitStores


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

open Quic.RISCV64.WordRAM

theorem patchCredit (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (u : RAMMachine) (v w : Address)
    (hv : v ∈ Quic.RxLimits.RISCV64.writeAddresses (limitBuffers a.input .linuxRV)) :
    bytes a (patchWord u (a.physical v) w) = written (bytes a u) v w := by
  obtain ⟨scope,fit⟩ := limitWritable e nz v hv
  exact store_bytes (s := u) e fit scope w

theorem Limited.bytes_eq (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (d : Limited a s t) :
    bytes a t = limitBytes (limitKey a.input .linuxRV) (bytes a s) := by
  refine (bytes_mem_congr (a := a) d.memory).trans ?_
  unfold Quic.RxLimits.RISCV64.modifiedMachine limitBytes
  dsimp only [limitGuest]
  have write := patchCredit e nz
  have w0 (u : RAMMachine) (v : Address) := write u
    (RxLimits.address (limitKey a.input .linuxRV).buffers.stream 320) v
    (List.mem_cons_self)
  have w1 (u : RAMMachine) (v : Address) := write u
    (RxLimits.address (limitKey a.input .linuxRV).buffers.connection 2136) v
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have w2 (u : RAMMachine) (v : Address) := write u
    (RxLimits.address (limitKey a.input .linuxRV).buffers.stream 328) v
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have w3 (u : RAMMachine) (v : Address) := write u (limitKey a.input .linuxRV).buffers.output v
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  split <;> split <;> simp only [w0,w1,w2,w3]

end Quic.OnStreamFrame.RISCV64
