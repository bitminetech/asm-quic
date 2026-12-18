import Proofs.QuicOnStreamWriteX86Branch

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 67, 4, [(.read,frameBase p,8)]⟩,
   ⟨p.entry + 71, 4, [(.read,p.event + 24,8)]⟩,
   ⟨p.entry + 75, 3, []⟩,
   ⟨p.entry + 78, 3, []⟩,
   ⟨p.entry + 81, 6, []⟩]

theorem count_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 67) (ptr : s.regs.rbp = streamPtr a.b a.x)
    {n : Address} (correct : n = BitVec.ofNat 64 a.x.count) :
    ∃ t, Runs a (countLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if n = 0 then 277 else 87) ∧
      t.regs.rbp = streamPtr a.b a.x ∧ t.regs.rbx = n ∧ t.regs.rax = n := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).count e.geometry
  rw [← correct] at read
  have fit := subvalid e.geometry.event hit
  have p17 := c.atPC (off := 67) pc
  let u18 := op488b0c24 s
  have r17 := site17 e p17
  have p18 : At a u18 71 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  let u19 := op488b4118 u18
  have r18 := site18 e p18
  have p19 : At a u19 75 := by
    refine ⟨?_,c.live,c.frame⟩
    change u18.rip + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := op4889c3 u19
  have r19 := site19 e p19
  have p20 : At a u20 78 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.rip + 3 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := op4885c0 u20
  have r20 := site20 e p20
  have p21 : At a u21 81 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.rip + 3 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  have r21 := site21 e p21
  have cell : Cell os.profile (buffers a) (frameBase (buffers a)) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os,BitVec.add_zero])
      (by cases os <;> decide) (by decide)
  have event : u18.regs.rcx = a.b.event := by
    change s.mem.readSize .q (s.regs.rsp+0) = _
    rw [c.sp,show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega,read_word _ _ cell.fit]; exact c.event
  have value : u19.regs.rax = n := by
    change u18.mem.readSize .q (u18.regs.rcx+24) = _
    rw [event,read_word _ _ fit]; exact read
  have bit : Cc.e.eval u21.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .q u19.regs.rax u20.undefBit.1 u20.flags) = _
    rw [value,Quic.RxLimits.X86_64.logic_e]
  have path := ((((r17.append r18).append r19).append r20).append r21)
  let dest := if n = 0 then 277 else 87
  let t := {u21 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,ptr,value,value⟩
  have eq : op0f84be000000 u21 = t := by
    unfold op0f84be000000 t dest
    rw [bit,p21.pc]
    simp only [decide_eq_true_eq]
    by_cases h : n = 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 81 + 6 + 190 =
          a.b.entry + 277 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,finish_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p17.pc,p18.pc,p19.pc,p20.pc,p21.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,event,Bool.false_eq_true,if_false,show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega,show a.b.event + 0 = a.b.event by bv_omega] at path
  exact path

end Quic.OnStreamWrite.X86_64
