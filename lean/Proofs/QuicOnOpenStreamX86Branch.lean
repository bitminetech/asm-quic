import Proofs.QuicOnOpenStreamX86Offset

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def flagLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 43, 6, [(.read,flagAt p x,8)]⟩,
   ⟨p.entry + 49, 2, []⟩]

theorem flag_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 43) (nz : a.x.offset ≠ 0)
    {flag : Address} (correct : flag = stateFlag a.x)
    (result : s.regs.rax = a.x.offset) :
    ∃ t, Runs a (flagLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if flag ≠ 2 then 108 else 51) := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.flag e.geometry nz
  rw [← correct] at read
  have fit := subvalid e.geometry.state hit
  have p13 := c.atPC (off := 43) pc
  let u14 : Cpu := {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+s.regs.rax+8)) 2 s.flags,rip := s.rip+6}
  have r13 := site13 e p13
  have p14 : At a u14 49 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 6 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have loc : s.regs.rbx + s.regs.rax + 8 = flagAt a.b a.x := by
    rw [c.state,result]; rfl
  have value : s.mem.readSize .q (s.regs.rbx + s.regs.rax + 8) = flag := by
    rw [loc,read_word _ _ fit]; exact read
  have r14 := site14 e p14
  have bit : Cc.ne.eval u14.flags = decide (flag ≠ 2) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx + s.regs.rax + 8)) 2 s.flags) = _
    rw [value,Quic.RxLimits.X86_64.cmp_ne]; simp [eq_comm]
  have path := (r13.append r14)
  let dest := if flag ≠ 2 then 108 else 51
  let t := {u14 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl⟩
  have eq : op7539 u14 = t := by
    unfold op7539 t dest
    rw [bit,p14.pc]
    simp only [decide_eq_true_eq]
    by_cases h : flag ≠ 2
    · have dst : (buffers a).entry + BitVec.ofNat 64 49 + 2 + 57 =
          a.b.entry + 108 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,notification_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p13.pc,p14.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.state,result,show a.x.offset * Scale.s1.toVal = a.x.offset from BitVec.mul_one _] at path
  exact path

end Quic.OnOpenStream.X86_64
