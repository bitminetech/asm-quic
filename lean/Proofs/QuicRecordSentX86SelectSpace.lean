import Proofs.QuicRecordSentSpaceField
import Proofs.QuicRecordSentX86SpaceRun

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

def selectSpaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 211, 5, [(.read,frameBase p + 8,8)]⟩,
   ⟨p.entry + 216, 3, []⟩]

theorem selectSpace (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 211)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = BitVec.ofNat 64 (Space.offset a.x.selected)) :
    ∃ t, Runs a (selectSpaceLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 219 ∧
      t.regs.rax = a.b.selected a.x := by
  have g := e.geometry
  have read : wordAt (bytes s.mem) (frameBase a.b + 8) = BitVec.ofNat 64 (Space.offset a.x.selected) := by
    rw [locPos a.b os]; exact result
  have fit : (frameBase a.b + 8).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b os]; exact g.resultValid
  have p49 := c.atPC (off := 211) pc
  let u50 := op488b442408 s
  have r49 := site49 e p49
  have p50 : At a u50 216 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  let u51 := op4c01e0 u50
  have r50 := site50 e p50
  have p51 : At a u51 219 := by
    refine ⟨?_,c.live,c.frame⟩
    change u50.rip + 3 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have ptr : u51.regs.rax = a.b.selected a.x := by
    change s.mem.readSize .q (s.regs.rsp+8) + s.regs.r12 = _
    rw [c.conn,c.sp,read_word _ _ fit,read,BitVec.add_comm]
    exact selected_eq _ _
  refine ⟨u51,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p51.pc,ptr⟩
  have run := (r49.append r50)
  simp only [observe,p49.pc,p50.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.sp,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
