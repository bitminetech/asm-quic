import Proofs.QuicStreamNewX86Setup

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat}

def connEvents (p : Buffers) := connStageLog p ++ connCall p ++ connLog p

theorem lookup_conn (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 86)
    (x : s.regs.rax = BitVec.ofNat 64 a.input.layout.base.conn)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn)
    (req : s.regs.rbp = (buffers a).offset)
    (slot : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i))
    (d : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset) :
    ∃ t, Runs a (connEvents (buffers a)) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 113 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 a.input.layout.owner ∧
      t.regs.rbx = ptr (buffers a) a.input.layout.base.conn ∧
      t.regs.rbp = (buffers a).offset ∧
      t.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := by
  obtain ⟨y,r1,staged,conn1,req1,slot1⟩ :=
    stage_conn e c pc x conn req slot
  obtain ⟨z,r2,call,req2,slot2⟩ :=
    conn_setup e staged conn1 req1 slot1
  obtain ⟨t,r3,post⟩ := conn_run e (call.ready e d)
  have h := call.resume e call.stack post
  have ret := h.pc
  rw [conn_site e,BitVec.add_assoc] at ret
  have keys := post.kept
  simp only [Quic.ConnIndex.X86_64.nonvolatile,Prod.mk.injEq] at keys
  exact ⟨t,(r1.append r2).append r3,⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state⟩,
    ret,h.result,h.conn,keys.2.1.trans req2,keys.2.2.2.1.trans slot2⟩

def indexEvents (p : Buffers) := indexStageLog p ++ indexCall p ++ indexLog p

theorem lookup_index (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 214)
    (x : s.regs.rax = BitVec.ofNat 64 (a.input.layout.base.slot i))
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table)
    (ok : i < a.input.layout.count) :
    ∃ t, Runs a (indexEvents (buffers a)) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 241 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 i ∧
      t.regs.rbx = ptr (buffers a) a.input.layout.base.conn := by
  obtain ⟨y,r1,staged,conn1⟩ :=
    stage_index e c pc x conn
  obtain ⟨z,r2,call⟩ :=
    index_setup e staged conn1
  obtain ⟨t,r3,post⟩ := index_run e ok (call.ready e d)
  have h := call.resume e call.stack post
  have ret := h.pc
  rw [index_site e,BitVec.add_assoc] at ret
  exact ⟨t,(r1.append r2).append r3,⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state⟩,
    ret,h.result,h.conn⟩

end Quic.StreamNew.X86_64
