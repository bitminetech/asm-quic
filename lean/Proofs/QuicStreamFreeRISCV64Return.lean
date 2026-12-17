import Proofs.QuicStreamFreeRISCV64Grant
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {ret value : Address}

structure Looked (a : Invocation) (s t : RAMMachine) (ret value : Address) : Prop where
  pc : t.regs.get? .PC = some ret
  kept : ∀ j : Register, j ≠ .PC → j ≠ .nextPC → j ≠ .x10 → j ≠ .x13 → j ≠ .x14 → j ≠ .x15 →
    t.regs.get? j = s.regs.get? j
  mem : t.mem = (patch s (a.physical (outputCell (buffers a))) 8 value).mem

theorem Looked.frame (e : Loaded load a) (h : Looked a s t ret value)
    (f : Framed a s) :
    Framed a t ∧ bytes a t = written (bytes a s) (outputCell (buffers a)) value := by
  have out := outputCell_fit e
  have scope : canWrite (buffers a) (outputCell (buffers a)) 8 :=
    ⟨.inr rfl,out.aligned,.inr out.write⟩
  have mem : bytes a t = written (bytes a s) (outputCell (buffers a)) value := by
    rw [bytes_mem_congr (a := a) (s := t) (t := patch s _ 8 value) h.mem]
    exact store_bytes e out.fit scope value
  refine ⟨f.word (f.1.trans ?_) scope mem,mem⟩
  have frame := patch_frame e s _ 8 value scope
  constructor
  · intro j safe
    simp only [ScratchRegister,not_or] at safe
    symm
    obtain ⟨pc,next,_,_,_,ten,_,_,r13,r14,r15,_⟩ := safe
    exact h.kept j pc next ten r13 r14 r15
  · intro i hi
    rw [h.mem]
    exact frame.ram i hi
  · intro i hi
    rw [h.mem]
    exact frame.retains i hi

end Quic.StreamFree.RISCV64
