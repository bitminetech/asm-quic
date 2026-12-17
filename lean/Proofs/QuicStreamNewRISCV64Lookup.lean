import Proofs.QuicStreamNewRISCV64Setup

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

variable {m : Bytes} {i : Nat}

def connEvents (p : Buffers) := connStageLog p ++ connCall p ++ connLog p

theorem lookup_conn (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 74))
    (x : HasWord s 5 (BitVec.ofNat 64 a.input.layout.base.conn))
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn))
    (req : HasWord s 8 ((buffers a).offset))
    (slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i)))
    (d : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset) :
    ∃ t, Runs a (connEvents (buffers a)) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 88) ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = BitVec.ofNat 64 a.input.layout.owner ∧
      HasWord t 9 (ptr (buffers a) a.input.layout.base.conn) ∧
      HasWord t 8 ((buffers a).offset) ∧
      HasWord t 20 (ptr (buffers a) (a.input.layout.base.slot i)) := by
  obtain ⟨y,r1,staged,conn1,req1,slot1⟩ :=
    stage_conn e c pc x conn req slot
  obtain ⟨z,r2,call,req2,slot2⟩ :=
    conn_setup e staged conn1 req1 slot1
  obtain ⟨t,r3,post⟩ := conn_run e (call.ready e d)
  have h := call.resume e call.stack post
  have ret := h.pc
  rw [conn_site e,BitVec.add_assoc] at ret
  exact ⟨t,(r1.append r2).append r3,⟨h.frame,h.view,h.spill,h.sp,h.state⟩,
    ret,h.result,h.conn,
    (post.kept .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans req2,
    (post.kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans slot2⟩

def indexEvents (p : Buffers) := indexStageLog p ++ indexCall p ++ indexLog p

theorem lookup_index (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 174))
    (x : HasWord s 5 (BitVec.ofNat 64 (a.input.layout.base.slot i)))
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn))
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table)
    (ok : i < a.input.layout.count) :
    ∃ t, Runs a (indexEvents (buffers a)) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 188) ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = BitVec.ofNat 64 i ∧
      HasWord t 9 (ptr (buffers a) a.input.layout.base.conn) := by
  obtain ⟨y,r1,staged,conn1⟩ :=
    stage_index e c pc x conn
  obtain ⟨z,r2,call⟩ :=
    index_setup e staged conn1
  obtain ⟨t,r3,post⟩ := index_run e ok (call.ready e d)
  have h := call.resume e call.stack post
  have ret := h.pc
  rw [index_site e,BitVec.add_assoc] at ret
  exact ⟨t,(r1.append r2).append r3,⟨h.frame,h.view,h.spill,h.sp,h.state⟩,
    ret,h.result,h.conn⟩

end Quic.StreamNew.RISCV64
