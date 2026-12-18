import Proofs.QuicOnStreamWriteRISCV64ResetEntry
import Proofs.QuicOnStreamWriteResetMemory
import Proofs.QuicStreamResetLocalRISCV64Total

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

variable {i : ResetInput a s} {es : List Event}

theorem reset_memory (e : Loaded load a) (k : ResetReady a s)
    (h : Quic.StreamResetLocal.RISCV64.Completed a.calls.reset (resetCall a s i) es t) :
    Framed a t ∧ Spill (saveBase a.b) (saved a) (bytes a t) := by
  have mem : ResetFrame .linuxRV a.b (bytes a s) (bytes a t) := by
    intro v hv
    exact h.memory _ (fun bad => bad hv)
  have stable := h.abi.2
  have frame : CallFrame a t :=
    ⟨fun j hj => (k.frame.1.regs _ hj).trans (stable.regs j fun bad => hj (.inl bad)),
      fun j hj => (k.frame.1.ram _ hj).trans (stable.ram _ hj),
      fun j hj => stable.retains j (k.frame.1.retains j hj)⟩
  refine ⟨⟨frame,fun v hv => (mem v (reset_protected e.geometry hv)).trans (k.frame.2 v hv)⟩,?_⟩
  intro j hj
  have eq := saved_position e j hj
  exact (mem.stack e.geometry (save_cell e j hj).read (by unfold buffers; omega)).trans (k.spill _ hj)

end Quic.OnStreamWrite.RISCV64
