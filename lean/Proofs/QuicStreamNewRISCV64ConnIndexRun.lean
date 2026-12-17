import Proofs.QuicStreamNewRISCV64ConnIndexPath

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
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def connLog (p : Buffers) : List Event :=
  [⟨p.connEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.connEntry + 2, 2, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 4, 4, []⟩,
   ⟨p.connEntry + 6, 2, []⟩,
   ⟨p.connEntry + 8, 4, []⟩,
   ⟨p.connEntry + 10, 4, []⟩,
   ⟨p.connEntry + 14, 2, []⟩,
   ⟨p.connEntry + 16, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 18, 2, []⟩,
   ⟨p.connEntry + 20, 4, []⟩]

theorem conn_run (e : Loaded load a)
    (r : LookupReady a s a.calls.conn.actualEntry (a.calls.conn.actualCall + 4)
      (ptr (buffers a) 912) (inputCell (buffers a))
      (Quic.StreamFree.word Quic.ConnAt.tableOffset) (Quic.StreamFree.word a.input.layout.base.conn)) :
    ∃ t, Runs a (connLog (buffers a)) s t ∧ Looked a s t (a.calls.conn.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.owner) := by
  obtain ⟨c,init,entry,safe⟩ := conn_entry e r
  have machine : c.p.entry = s := by rw [init]; rfl
  have dest : c.p.pc = a.calls.conn.actualEntry := by rw [init]; rfl
  have path := conn_steps e c dest (by rwa [machine])
  obtain ⟨_,post,⟨pc,kept⟩,_⟩ := Quic.ConnIndex.RISCV64.replayAt _ ⟨c,s⟩ entry
  have output : (Quic.ConnIndex.RISCV64.call10 c.p).mem =
      (Quic.RISCV64.WordRAM.patchWord s c.p.physical
        (Quic.ConnIndex.result (mappedBytes c.mapping c.p.tablePtr 8)
          (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index] at output
  have value : Quic.ConnIndex.result c.p.table c.p.index = (Quic.StreamFree.word a.input.layout.owner) := by
    rw [init]
    exact Resources.ownerIndex (p := buffers a) a.input e.geometry
  have phys : c.p.physical = a.physical (outputCell (buffers a)) := by
    rw [init,lookup_dest]
    rfl
  rw [value,phys] at output
  refine ⟨Quic.ConnIndex.RISCV64.call10 c.p,?_,pc,kept,output⟩
  have t0 : reg (Quic.ConnIndex.RISCV64.call1 c.p) .x10 = (ptr (buffers a) 912) := by
    simp [Quic.ConnIndex.RISCV64.call1,Quic.ConnIndex.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.tableReg]
    rw [init]
    rfl
  have t1 : reg c.p.entry .x11 = (inputCell (buffers a)) := by
    simp [reg,c.indexReg]
    rw [init]
    rfl
  have res : reg (Quic.ConnIndex.RISCV64.call7 c.p) .x12 = outputCell (buffers a) := by
    simp [Quic.ConnIndex.RISCV64.call1,Quic.ConnIndex.RISCV64.call2,Quic.ConnIndex.RISCV64.call3,Quic.ConnIndex.RISCV64.call4,Quic.ConnIndex.RISCV64.call5,Quic.ConnIndex.RISCV64.call6,Quic.ConnIndex.RISCV64.call7,
      Quic.ConnIndex.RISCV64.advance,reg,put,Std.ExtDHashMap.get?_insert,c.outputReg]
    rw [init]
    rfl
  change Runs a
    [⟨c.p.pc + 0, 4, [(.read, reg c.p.entry .x11, 8)]⟩,
     ⟨c.p.pc + 2, 2, [(.read, reg (Quic.ConnIndex.RISCV64.call1 c.p) .x10, 8)]⟩,
     ⟨c.p.pc + 4, 4, []⟩,
     ⟨c.p.pc + 6, 2, []⟩,
     ⟨c.p.pc + 8, 4, []⟩,
     ⟨c.p.pc + 10, 4, []⟩,
     ⟨c.p.pc + 14, 2, []⟩,
     ⟨c.p.pc + 16, 4, [(.write, reg (Quic.ConnIndex.RISCV64.call7 c.p) .x12, 8)]⟩,
     ⟨c.p.pc + 18, 2, []⟩,
     ⟨c.p.pc + 20, 4, []⟩]
    c.p.entry (Quic.ConnIndex.RISCV64.call10 c.p) at path
  rw [t0,t1,res,machine,dest] at path
  exact path

end Quic.StreamNew.RISCV64
