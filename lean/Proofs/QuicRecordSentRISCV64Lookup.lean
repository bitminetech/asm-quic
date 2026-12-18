import Proofs.QuicRecordSentRISCV64Locator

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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.RISCV64.WordRAM

def Preserved (r : Register) := ¬ duringCall r ∨ r ∈ [.x2,.x9,.x18,.x19]

theorem locatorReturn (e : Loaded load a) {m : Bytes} (h : Held a m s)
    (keep : ∀ r, Preserved r → t.regs.get? r = s.regs.get? r)
    {w} (mem : t.mem = (patchWord s (a.physical (a.b.locator .linuxRV)) w).mem) :
    Control a m t ∧ wordAt (bytes a t) (a.b.locator .linuxRV) = w := by
  have write := locatorWrite e
  have f := h.frame.1.trans (patch_frame e s _ 8 w write)
  have out : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.1.regs r hr).trans (keep r (.inl hr)).symm,?_,?_⟩
    · intro i hi
      rw [mem]
      exact f.ram i hi
    · intro i hi
      rw [mem]
      exact f.retains i hi
  have store : bytes a t = written (bytes a s) (a.b.locator .linuxRV) w :=
    (bytes_mem_congr mem).trans (store_bytes e e.geometry.resultValid write w)
  obtain ⟨view,spill,result⟩ := locatorEffects e h.view h.spill store
  refine ⟨⟨h.frame.word out write store,view,spill,?_,?_,?_,?_⟩,result⟩
  · exact (keep .x2 (.inr (by decide))).trans h.sp
  · exact (keep .x9 (.inr (by decide))).trans h.state
  · exact (keep .x18 (.inr (by decide))).trans h.request
  · exact (keep .x19 (.inr (by decide))).trans h.conn

end Quic.RecordSent.RISCV64
