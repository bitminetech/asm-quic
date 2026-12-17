import Proofs.QuicStreamFreeRISCV64ConnAtPath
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

theorem conn_run (e : Loaded load a)
    (r : LookupReady a s a.calls.conn.actualEntry (a.calls.conn.actualCall + 4)
      (ptr (buffers a) 912) (ptr (buffers a) (a.input.layout.stream + 8))
      (Quic.StreamFree.word ConnAt.tableOffset) (Quic.StreamFree.word a.input.layout.owner)) :
    ∃ t, Runs a (connLog (buffers a) a.input.layout) s t ∧ Looked a s t (a.calls.conn.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.conn) := by
  obtain ⟨c,init,entry,safe⟩ := conn_entry e r
  have machine : c.p.entry = s := by rw [init]; rfl
  have dest : c.p.pc = a.calls.conn.actualEntry := by rw [init]; rfl
  have path := conn_steps e c dest (by rwa [machine])
  obtain ⟨_,post,⟨pc,kept⟩,_⟩ := Quic.ConnAt.RISCV64.replayAt _ ⟨c,s⟩ entry
  have output : (Quic.ConnAt.RISCV64.call9 c.p).mem =
      (Quic.RISCV64.WordRAM.patchWord s c.p.physical
        (Quic.ConnAt.result (mappedBytes c.mapping c.p.tablePtr 8)
          (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index] at output
  have value : Quic.ConnAt.result c.p.table c.p.index = (Quic.StreamFree.word a.input.layout.conn) := by
    rw [init]
    exact (a.input.arena e.geometry).connection_result
  have phys : c.p.physical = a.physical (outputCell (buffers a)) := by
    rw [init,lookup_dest]
    rfl
  rw [value,phys] at output
  refine ⟨Quic.ConnAt.RISCV64.call9 c.p,?_,pc,kept,output⟩
  have t0 : reg (Quic.ConnAt.RISCV64.call1 c.p) .x10 = (ptr (buffers a) 912) := by
    simp [Quic.ConnAt.RISCV64.call1,Quic.ConnAt.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.tableReg]
    rw [init]
    rfl
  have t1 : reg c.p.entry .x11 = (ptr (buffers a) (a.input.layout.stream + 8)) := by
    simp [reg,c.indexReg]
    rw [init]
    rfl
  have res : reg (Quic.ConnAt.RISCV64.call6 c.p) .x12 = outputCell (buffers a) := by
    simp [Quic.ConnAt.RISCV64.call1,Quic.ConnAt.RISCV64.call2,Quic.ConnAt.RISCV64.call3,Quic.ConnAt.RISCV64.call4,Quic.ConnAt.RISCV64.call5,Quic.ConnAt.RISCV64.call6,
      Quic.ConnAt.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.outputReg]
    rw [init]
    rfl
  change Runs a
    [⟨c.p.pc + 0, 4, [(.read, reg c.p.entry .x11, 8)]⟩,
     ⟨c.p.pc + 2, 2, [(.read, reg (Quic.ConnAt.RISCV64.call1 c.p) .x10, 8)]⟩,
     ⟨c.p.pc + 4, 4, []⟩,
     ⟨c.p.pc + 8, 4, []⟩,
     ⟨c.p.pc + 12, 4, []⟩,
     ⟨c.p.pc + 14, 2, []⟩,
     ⟨c.p.pc + 16, 4, [(.write, reg (Quic.ConnAt.RISCV64.call6 c.p) .x12, 8)]⟩,
     ⟨c.p.pc + 18, 2, []⟩,
     ⟨c.p.pc + 20, 4, []⟩]
    c.p.entry (Quic.ConnAt.RISCV64.call9 c.p) at path
  rw [t0,t1,res,machine,dest] at path
  have owner : ptr (buffers a) (a.input.layout.stream + 8) =
      stateAt (buffers a) a.input.layout.stream + 8 := by
    unfold ptr stateAt
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [owner] at path
  exact path

end Quic.StreamFree.RISCV64
