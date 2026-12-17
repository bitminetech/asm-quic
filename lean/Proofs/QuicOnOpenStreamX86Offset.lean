import Proofs.QuicOnOpenStreamX86Flag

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

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 33, 5, [(.read,frameBase p + 8,8)]⟩,
   ⟨p.entry + 38, 3, []⟩,
   ⟨p.entry + 41, 2, []⟩]

theorem offset_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 33)
    (result : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if a.x.offset = 0 then 108 else 43) ∧
      t.regs.rax = a.x.offset := by
  have cell := request_cell e
  rw [request_addr a.b os] at result
  have p10 := c.atPC (off := 33) pc
  let u11 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}
  have r10 := site10 e p10
  have p11 : At a u11 38 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op4885c0 u11
  have r11 := site11 e p11
  have p12 : At a u12 41 := by
    refine ⟨?_,c.live,c.frame⟩
    change u11.rip + 3 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have value : u11.regs.rax = a.x.offset := by
    change s.mem.readSize .q (s.regs.rsp+8) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r12 := site12 e p12
  have bit : Cc.e.eval u12.flags = decide (a.x.offset = 0) := by
    change Cc.e.eval (Flags.logic .q u11.regs.rax u11.undefBit.1 u11.flags) = _
    rw [value,Quic.RxLimits.X86_64.logic_e]
  have path := ((r10.append r11).append r12)
  let dest := if a.x.offset = 0 then 108 else 43
  let t := {u12 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : op7441 u12 = t := by
    unfold op7441 t dest
    rw [bit,p12.pc]
    by_cases h : a.x.offset = 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 41 + 2 + 65 =
          a.b.entry + 108 := by unfold buffers; bv_omega
      simp only [h,decide_true,if_true,dst,Cpu.setRipChecked,notification_pc e]
      rfl
    · simp only [h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p10.pc,p11.pc,p12.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega] at path
  exact path

end Quic.OnOpenStream.X86_64
