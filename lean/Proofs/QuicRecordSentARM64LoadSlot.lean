import Proofs.QuicRecordSentARM64State

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem locPos (b : Buffers) (os : OS) :
    frameBase b + 64 = b.locator os.profile := by cases os <;> rfl

def loadSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 52, 4, [(.read,frameBase p + 64,8)]⟩,
   ⟨p.entry + 56, 4, []⟩]

theorem loadSlot (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 52)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = BitVec.ofNat 64 a.x.record) :
    ∃ t, Runs a (loadSlotLog a.b) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 60 ∧
      reg t 10 = a.b.slot a.x := by
  have g := e.geometry
  have read : wordAt (bytes s.mem) (frameBase a.b + 64) = BitVec.ofNat 64 a.x.record := by
    rw [locPos a.b os]; exact result
  have fit : (frameBase a.b + 64).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b os]; exact g.resultValid
  have allow : s.mem.canRead (s.sp+64) 8 = true := by
    rw [c.sp,locPos _ os]
    exact Framed.read e c.frame _ _ (.inr (.inr g.resultSlot))
  have p13 := c.atPC (off := 52) pc
  let u14 := opf94023e9 s
  have r13 := site13 e p13 (aligned_sp e c.sp) allow
  have p14 : At a u14 56 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op8b09026a u14
  have r14 := site14 e p14
  have p15 : At a u15 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u15 10 = a.b.slot a.x := by
    change reg s 19 + s.mem.read64 (s.sp+64) = _
    rw [c.state,c.sp,read_word _ _ fit,read]
    rfl
  refine ⟨u15,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p15.pc,ptr⟩
  have run := (r13.append r14)
  simp only [observe,c.sp,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
