import Proofs.QuicStreamFreeRISCV64StreamIndexPath
import Proofs.QuicStreamFreeRISCV64Return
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

theorem index_run (e : Loaded load a)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.table) (Quic.StreamFree.word a.input.layout.stream)) :
    ∃ t, Runs a (indexLog (buffers a)) s t ∧ Looked a s t (a.calls.index.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.index) := by
  obtain ⟨c,init,entry,safe⟩ := index_entry e r
  have machine : c.p.entry = s := by rw [init]; rfl
  have dest : c.p.pc = a.calls.index.actualEntry := by rw [init]; rfl
  have path := index_steps e c dest (by rwa [machine])
  obtain ⟨_,post,⟨pc,kept⟩,_⟩ := Quic.StreamIndex.RISCV64.replayAt _ ⟨c,s⟩ entry
  have output : (Quic.StreamIndex.RISCV64.call10 c.p).mem =
      (Quic.RISCV64.WordRAM.patchWord s c.p.physical
        (Quic.StreamIndex.result (mappedBytes c.mapping c.p.tablePtr 8)
          (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index] at output
  have value : Quic.StreamIndex.result c.p.table c.p.index = (Quic.StreamFree.word a.input.layout.index) := by
    rw [init]
    exact (a.input.arena e.geometry).reverse_result a.input.selected
  have phys : c.p.physical = a.physical (outputCell (buffers a)) := by
    rw [init,lookup_dest]
    rfl
  rw [value,phys] at output
  refine ⟨Quic.StreamIndex.RISCV64.call10 c.p,?_,pc,kept,output⟩
  have t0 : reg (Quic.StreamIndex.RISCV64.call1 c.p) .x10 = (ptr (buffers a) 928) := by
    simp [Quic.StreamIndex.RISCV64.call1,Quic.StreamIndex.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.tableReg]
    rw [init]
    rfl
  have t1 : reg c.p.entry .x11 = (inputCell (buffers a)) := by
    simp [reg,c.indexReg]
    rw [init]
    rfl
  have res : reg (Quic.StreamIndex.RISCV64.call7 c.p) .x12 = outputCell (buffers a) := by
    simp [Quic.StreamIndex.RISCV64.call1,Quic.StreamIndex.RISCV64.call2,Quic.StreamIndex.RISCV64.call3,Quic.StreamIndex.RISCV64.call4,Quic.StreamIndex.RISCV64.call5,Quic.StreamIndex.RISCV64.call6,Quic.StreamIndex.RISCV64.call7,
      Quic.StreamIndex.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.outputReg]
    rw [init]
    rfl
  change Runs a
    [⟨c.p.pc + 0, 4, [(.read, reg c.p.entry .x11, 8)]⟩,
     ⟨c.p.pc + 2, 2, [(.read, reg (Quic.StreamIndex.RISCV64.call1 c.p) .x10, 8)]⟩,
     ⟨c.p.pc + 4, 4, []⟩,
     ⟨c.p.pc + 6, 4, []⟩,
     ⟨c.p.pc + 10, 4, []⟩,
     ⟨c.p.pc + 14, 4, []⟩,
     ⟨c.p.pc + 18, 2, []⟩,
     ⟨c.p.pc + 20, 4, [(.write, reg (Quic.StreamIndex.RISCV64.call7 c.p) .x12, 8)]⟩,
     ⟨c.p.pc + 22, 2, []⟩,
     ⟨c.p.pc + 24, 4, []⟩]
    c.p.entry (Quic.StreamIndex.RISCV64.call10 c.p) at path
  rw [t0,t1,res,machine,dest] at path
  exact path

end Quic.StreamFree.RISCV64
