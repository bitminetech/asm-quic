import Proofs.QuicRecordSentSpaceField
import Proofs.QuicRecordSentARM64SpaceRun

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

def selectSpaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 192, 4, [(.read,frameBase p + 64,8)]⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem selectSpace (e : Loaded load a) (c : Control a (accountArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 192)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = BitVec.ofNat 64 (Space.offset a.x.selected)) :
    ∃ t, Runs a (selectSpaceLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 200 ∧
      reg t 10 = a.b.selected a.x := by
  have g := e.geometry
  have read : wordAt (bytes s.mem) (frameBase a.b + 64) = BitVec.ofNat 64 (Space.offset a.x.selected) := by
    rw [locPos a.b os]; exact result
  have fit : (frameBase a.b + 64).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b os]; exact g.resultValid
  have allow : s.mem.canRead (s.sp+64) 8 = true := by
    rw [c.sp,locPos _ os]
    exact Framed.read e c.frame _ _ (.inr (.inr g.resultSlot))
  have p48 := c.atPC (off := 192) pc
  let u49 := opf94023e9 s
  have r48 := site48 e p48 (aligned_sp e c.sp) allow
  have p49 : At a u49 196 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := op8b0902aa u49
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,c.live,c.frame⟩
    change u49.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u50 10 = a.b.selected a.x := by
    change reg s 21 + s.mem.read64 (s.sp+64) = _
    rw [c.conn,c.sp,read_word _ _ fit,read]
    exact selected_eq _ _
  refine ⟨u50,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p50.pc,ptr⟩
  have run := (r48.append r49)
  simp only [observe,c.sp,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
