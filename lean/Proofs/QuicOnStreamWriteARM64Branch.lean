import Proofs.QuicOnStreamWriteARM64Offset
import Proofs.QuicOnStreamWriteSelection

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def flagLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, [(.read,flagAt p x,8)]⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, []⟩]

theorem flag_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 52) (nz : a.x.offset ≠ 0)
    {flag : Address} (correct : flag = a.x.flags)
    (result : reg s 0 = a.x.offset) :
    ∃ t, Runs a (flagLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if flag &&& 2064 ≠ 0 then 264 else 72) ∧
      reg t 20 = streamPtr a.b a.x := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.flag e.geometry nz
  rw [← correct] at read
  have fit := subvalid e.geometry.state hit
  have p13 := c.atPC (off := 52) pc
  let u14 := op8b000274 s
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u14 20 = streamPtr a.b a.x := by
    change reg s 19 + reg s 0 = _
    rw [c.state,result]; rfl
  have loc : reg u14 20 + 48 = flagAt a.b a.x := congrArg (· + 48) ptr
  let u15 := opf9401a89 u14
  have r14 := site14 e p14 (by rw [loc]; exact c.frame.read e _ _ (.inr (.inl hit)))
  have p15 : At a u15 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := opd281020a u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := opea0a013f u16
  have r16 := site16 e p16
  have p17 : At a u17 68 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  have r17 := site17 e p17
  have value : reg u15 9 = flag := by
    change u14.mem.read64 (reg u14 20 + 48) = _
    rw [loc,read_word _ _ fit]; exact read
  have bit : ConditionHolds .NE u17.pstate = decide (flag &&& 2064 ≠ 0) := by
    change (!((reg u15 9 &&& 2064) == 0#64)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  have path := ((((r13.append r14).append r15).append r16).append r17)
  let dest := if flag &&& 2064 ≠ 0 then 264 else 72
  let t := {u17 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,ptr⟩
  have eq : op54000621 u17 = t := by
    unfold op54000621 t dest
    rw [bit,p17.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,loc] at path
  exact path

end Quic.OnStreamWrite.ARM64
