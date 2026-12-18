import Proofs.QuicRecordSentX86State

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem locPos (b : Buffers) (os : OS) :
    frameBase b + 8 = b.locator os.profile := by cases os <;> rfl

def loadSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 44, 5, [(.read,frameBase p + 8,8)]⟩,
   ⟨p.entry + 49, 3, []⟩]

theorem loadSlot (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 44)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = BitVec.ofNat 64 a.x.record) :
    ∃ t, Runs a (loadSlotLog a.b) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 52 ∧
      t.regs.rax = a.b.slot a.x := by
  have g := e.geometry
  have read : wordAt (bytes s.mem) (frameBase a.b + 8) = BitVec.ofNat 64 a.x.record := by
    rw [locPos a.b os]; exact result
  have fit : (frameBase a.b + 8).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b os]; exact g.resultValid
  have p13 := c.atPC (off := 44) pc
  let u14 := op488b442408 s
  have r13 := site13 e p13
  have p14 : At a u14 49 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op4801d8 u14
  have r14 := site14 e p14
  have p15 : At a u15 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.rip + 3 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have ptr : u15.regs.rax = a.b.slot a.x := by
    change s.mem.readSize .q (s.regs.rsp+8) + s.regs.rbx = _
    rw [c.state,c.sp,read_word _ _ fit,read,BitVec.add_comm]
    rfl
  refine ⟨u15,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p15.pc,ptr⟩
  have run := (r13.append r14)
  simp only [observe,p13.pc,p14.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.sp,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
