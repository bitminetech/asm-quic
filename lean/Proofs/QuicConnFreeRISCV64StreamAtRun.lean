import Proofs.QuicConnFreeRISCV64StreamAtPath
import Proofs.QuicConnFreeRISCV64Return
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem slot_run (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.streams)
    (r : LookupReady a s a.calls.slot.actualEntry (a.calls.slot.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word i)) :
    ∃ t, Runs a (slotLog (buffers a)) s t ∧ Looked a s t (a.calls.slot.actualCall + 4)
      (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
  obtain ⟨c,init,entry,safe⟩ := slot_entry e ok r
  have machine : c.p.entry = s := by rw [init]; rfl
  have dest : c.p.pc = a.calls.slot.actualEntry := by rw [init]; rfl
  have path := slot_steps e c dest (by rwa [machine])
  obtain ⟨_,post,⟨pc,kept⟩,_⟩ := Quic.StreamAt.RISCV64.replayAt _ ⟨c,s⟩ entry
  have output : (Quic.StreamAt.RISCV64.call8 c.p).mem =
      (Quic.RISCV64.WordRAM.patchWord s c.p.physical
        (Quic.StreamAt.result (mappedBytes c.mapping c.p.tablePtr 8)
          (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index] at output
  have value : Quic.StreamAt.result c.p.table c.p.index = (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
    rw [init]
    exact (a.input.arena e.geometry).lookup_result ok
  have phys : c.p.physical = a.physical (outputCell (buffers a)) := by
    rw [init,lookup_dest]
    rfl
  rw [value,phys] at output
  refine ⟨Quic.StreamAt.RISCV64.call8 c.p,?_,pc,kept,output⟩
  have t0 : reg (Quic.StreamAt.RISCV64.call1 c.p) .x10 = (ptr (buffers a) 928) := by
    simp [Quic.StreamAt.RISCV64.call1,Quic.StreamAt.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.tableReg]
    rw [init]
    rfl
  have t1 : reg c.p.entry .x11 = (inputCell (buffers a)) := by
    simp [reg,c.indexReg]
    rw [init]
    rfl
  have res : reg (Quic.StreamAt.RISCV64.call5 c.p) .x12 = outputCell (buffers a) := by
    simp [Quic.StreamAt.RISCV64.call1,Quic.StreamAt.RISCV64.call2,Quic.StreamAt.RISCV64.call3,Quic.StreamAt.RISCV64.call4,Quic.StreamAt.RISCV64.call5,
      Quic.StreamAt.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.outputReg]
    rw [init]
    rfl
  change Runs a
    [⟨c.p.pc + 0, 4, [(.read, reg c.p.entry .x11, 8)]⟩,
     ⟨c.p.pc + 2, 2, [(.read, reg (Quic.StreamAt.RISCV64.call1 c.p) .x10, 8)]⟩,
     ⟨c.p.pc + 4, 4, []⟩,
     ⟨c.p.pc + 8, 4, []⟩,
     ⟨c.p.pc + 12, 4, []⟩,
     ⟨c.p.pc + 14, 2, [(.write, reg (Quic.StreamAt.RISCV64.call5 c.p) .x12, 8)]⟩,
     ⟨c.p.pc + 16, 4, []⟩,
     ⟨c.p.pc + 18, 2, []⟩]
    c.p.entry (Quic.StreamAt.RISCV64.call8 c.p) at path
  rw [t0,t1,res,machine,dest] at path
  exact path

end Quic.ConnFree.RISCV64
