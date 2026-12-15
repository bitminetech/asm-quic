import Proofs.QuicRecordAtX86_64
import Proofs.QuicDropSpaceRecordsX86Pre
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}


open Quic.RecordAt.X86_64 (EqualEntry inputWords referenceValue)

theorem recEntry (h : Nested c d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.rip = c.a.b.base-736) (x : s.regs.rdi = connection c.key)
    (y : s.regs.rsi = arg c.key) (z : s.regs.rdx = out c.key)
    (raw : s.mem.readSize .q (arg c.key) = w i)
    (lr : s.mem.readSize .q s.regs.rsp = c.a.b.base+65) :
    EqualEntry s (c.a.b.base-736) c.loan.readable c.loan.exclusive c.loan.executable ∧
    Quic.RecordAt.Registered.Position (inputWords s) ∧ referenceValue s = w (position c.a.r i) := by
  have header := h.mem.geometry hr
  have input : inputWords s = Registered.args c.a.r i := by
    change Quic.RecordAt.Registered.Input.mk (s.mem.readSize .q (s.regs.rdi+2192))
      (s.mem.readSize .q (s.regs.rdi+2200)) (s.mem.readSize .q (s.regs.rdi+2208))
      (s.mem.readSize .q s.regs.rsi) = _
    rw [x,y,raw,header.records,header.capacity,header.head];rfl
  obtain ⟨layout,scan,outVal⟩ := c.valid.lookup hi
  rw [← input] at scan outVal
  have fit : Fits c.a.b.ram (connection c.key) 2216 :=
    fits c.valid.ext (i := c.a.q.connection) (by have := c.valid.room;change _ ≤ c.a.b.extent;omega) (by decide)
  have code := c.protectedText (recordCode c.a.b) (by simp)
  have sep := separate c.valid.ext c.fs c.noAlias fit (outSlot c)
  obtain ⟨lo,io⟩ := frameSeparate c.key
  have onStack (p : Val) (f : Fits (stack c.a.b) p 8) (j : Nat) (hj : j < 8) :
      c.loan.readable (addr p j) := by
    refine (c.valid.reads c.l.stack (by simp) _ ?_).1
    rw [c.stackEq];exact f.atByte c.fs j hj
  refine ⟨⟨h.live,h.mem.code.record,pc,?_,?_,?_,?_,?_,h.direction,?_,?_,?_,?_,code.1,
    ?_,?_,?_,?_,code.2.2.2.2,?_,?_,?_,?_,?_⟩,scan,outVal⟩
  · rw [lr];exact c.canonicalCode.1 65 (by decide)
  · rw [x];exact c.valid.connAligned
  · rw [y];exact (slotAlign c).1
  · rw [z];exact (slotAlign c).2
  · rw [h.sp];exact c.fpAlign
  · rw [x];exact fit.valid c.valid.ext
  · rw [y];exact (argSlot c).valid c.fs
  · rw [z];exact (outSlot c).valid c.fs
  · rw [h.sp];exact (linkSlot c).valid c.fs
  · rw [x]
    intro j hj
    refine (c.valid.reads c.l.state (by simp) _ ?_).1
    rw [c.valid.state];exact fit.atByte c.valid.ext j hj
  · rw [y];exact onStack _ (argSlot c)
  · rw [z];exact outWritable c
  · rw [h.sp];exact onStack _ (linkSlot c)
  · rw [x,z];exact fun a b ha hb => sep a ha b hb
  · rw [y,z];exact fun a b ha hb => io a ha b hb
  · rw [h.sp,z];exact fun a b ha hb => lo a ha b hb
  · rw [z];exact protectedOut c (recordCode c.a.b) (by simp)
  · change Quic.RecordAt.RingLayout (inputWords s).ringBase (inputWords s).head
      (inputWords s).capacity (inputWords s).index
    rw [input];exact layout

theorem recReturn (h : Nested c d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.rip = c.a.b.base-736) (x : s.regs.rdi = connection c.key)
    (y : s.regs.rsi = arg c.key) (z : s.regs.rdx = out c.key)
    (raw : s.mem.readSize .q (arg c.key) = w i)
    (lr : s.mem.readSize .q s.regs.rsp = c.a.b.base+65) (idx : s.regs.r12 = w i) :
    ∃ t, Route c.a.b.base s (recordTrace c.key) t ∧ Loop c i d t ∧ t.rip = c.a.b.base+65 ∧
      t.mem.readSize .q (out c.key) = w (position c.a.r i) := by
  obtain ⟨e,pos,val⟩ := recEntry h hr hi pc x y z raw lr
  let t := Quic.RecordAt.X86_64.call s
  have path := Route.record (b := c.a.b.base) e pos lr (Quic.RecordAt.X86_64.fetchedSteps _ _ _ _ _ e)
  have trace := (Quic.RecordAt.X86_64.traceCoverage _ _ _ _ _ e).1
  rw [x,y,z,h.sp] at trace
  rw [trace] at path
  obtain ⟨_,sp,ip,live,nv,stable⟩ := Quic.RecordAt.X86_64.callGuarantee _ _ _ _ _ e
  have mem : t.mem = s.mem.writeSize .q (out c.key) (w (position c.a.r i)) := by
    have exactMem := (Quic.RecordAt.X86_64.exactEffect _ _ _ _ _ e).1
    rw [z,val] at exactMem;exact exactMem
  have post : Context c d 6 t.mem := by rw [mem];exact h.mem.putOut _
  refine ⟨t,path,⟨h.restore post live stable sp nv,(congrArg (·.2.2.1) nv).trans idx⟩,ip.trans lr,?_⟩
  rw [mem];exact Quic.TPInt.X86_64.read_write_word _ _ _

end Quic.DropSpaceRecords.X86_64
