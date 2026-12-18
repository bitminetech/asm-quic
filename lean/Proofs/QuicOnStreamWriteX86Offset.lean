import Proofs.QuicOnStreamWriteX86Flag

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 34, 5, [(.read,frameBase p + 8,8)]⟩,
   ⟨p.entry + 39, 3, []⟩,
   ⟨p.entry + 42, 6, []⟩]

theorem offset_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 34)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if a.x.offset = 0 then 277 else 48) ∧
      t.regs.rax = a.x.offset := by
  have cell := locator_cell e
  rw [locator_addr a.b os] at result
  have p11 := c.atPC (off := 34) pc
  let u12 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}
  have r11 := site11 e p11
  have p12 : At a u12 39 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op4885c0 u12
  have r12 := site12 e p12
  have p13 : At a u13 42 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.rip + 3 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have value : u12.regs.rax = a.x.offset := by
    change s.mem.readSize .q (s.regs.rsp+8) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r13 := site13 e p13
  have bit : Cc.e.eval u13.flags = decide (a.x.offset = 0) := by
    change Cc.e.eval (Flags.logic .q u12.regs.rax u12.undefBit.1 u12.flags) = _
    rw [value,Quic.RxLimits.X86_64.logic_e]
  have path := ((r11.append r12).append r13)
  let dest := if a.x.offset = 0 then 277 else 48
  let t := {u13 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value⟩
  have eq : op0f84e5000000 u13 = t := by
    unfold op0f84e5000000 t dest
    rw [bit,p13.pc]
    by_cases h : a.x.offset = 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 42 + 6 + 229 =
          a.b.entry + 277 := by unfold buffers; bv_omega
      simp only [h,decide_true,if_true,dst,Cpu.setRipChecked,finish_pc e]
      rfl
    · simp only [h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p11.pc,p12.pc,p13.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega] at path
  exact path

end Quic.OnStreamWrite.X86_64
