import Proofs.QuicOnStreamWriteX86Offset
import Proofs.QuicOnStreamWriteSelection

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 130000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def flagLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 48, 5, []⟩,
   ⟨p.entry + 53, 8, [(.read,flagAt p x,8)]⟩,
   ⟨p.entry + 61, 6, []⟩]

theorem logic_ne (v : Address) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q v u f) = decide (v ≠ 0) := by
  change (!(Cc.e.eval (Flags.logic .q v u f))) = _
  rw [Quic.RxLimits.X86_64.logic_e]
  simp

theorem flag_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 48) (nz : a.x.offset ≠ 0)
    {flag : Address} (correct : flag = a.x.flags)
    (result : s.regs.rax = a.x.offset) :
    ∃ t, Runs a (flagLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if flag &&& 2064 ≠ 0 then 277 else 67) ∧
      t.regs.rbp = streamPtr a.b a.x := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.flag e.geometry nz
  rw [← correct] at read
  have fit := subvalid e.geometry.state hit
  have p14 := c.atPC (off := 48) pc
  let u15 := op498d6c0500 s
  have r14 := site14 e p14
  have p15 : At a u15 53 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op48f7453010080000 u15
  have r15 := site15 e p15
  have p16 : At a u16 61 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.rip + 8 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have r16 := site16 e p16
  have ptr : u15.regs.rbp = streamPtr a.b a.x := by
    change s.regs.r13 + s.regs.rax = _
    rw [c.state,result]; rfl
  have loc : u15.regs.rbp + 48 = flagAt a.b a.x := congrArg (· + 48) ptr
  have value : u15.mem.readSize .q (u15.regs.rbp+48) = flag := by
    rw [loc,read_word _ _ fit]; exact read
  have bit : Cc.ne.eval u16.flags = decide (flag &&& 2064 ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q (u15.mem.readSize .q (u15.regs.rbp+48) &&& 2064) u15.undefBit.1 u15.flags) = _
    rw [value,logic_ne]
  have path := ((r14.append r15).append r16)
  let dest := if flag &&& 2064 ≠ 0 then 277 else 67
  let t := {u16 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,ptr⟩
  have eq : op0f85d2000000 u16 = t := by
    unfold op0f85d2000000 t dest
    rw [bit,p16.pc]
    simp only [decide_eq_true_eq]
    by_cases h : flag &&& 2064 ≠ 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 61 + 6 + 210 =
          a.b.entry + 277 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,finish_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p14.pc,p15.pc,p16.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,Bool.false_eq_true,if_false,show streamPtr a.b a.x + 0 = streamPtr a.b a.x by bv_omega] at path
  exact path

end Quic.OnStreamWrite.X86_64
