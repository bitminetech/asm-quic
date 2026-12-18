import Proofs.QuicOnStreamWriteX86Allocated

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

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 159, 5, [(.read,frameBase p + 24,8)]⟩,
   ⟨p.entry + 164, 3, []⟩,
   ⟨p.entry + 167, 2, []⟩]

theorem reply_test {off : Address} (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (active : Active a s) (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 159)
    (result : wordAt (bytes s.mem) (a.b.output os.profile) = off) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Control a (allocatedArena a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if off = 0 then 253 else 169) ∧
      t.regs.rax = off ∧ Active a t := by
  have cell := output_cell e
  rw [output_addr a.b os] at cell
  rw [output_addr a.b os] at result
  have p38 := c.atPC (off := 159) pc
  let u39 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}
  have r38 := site38 e p38
  have p39 : At a u39 164 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := op4885c0 u39
  have r39 := site39 e p39
  have p40 : At a u40 167 := by
    refine ⟨?_,c.live,c.frame⟩
    change u39.rip + 3 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have value : u39.regs.rax = off := by
    change s.mem.readSize .q (s.regs.rsp+24) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r40 := site40 e p40
  have bit : Cc.e.eval u40.flags = decide (off = 0) := by
    change Cc.e.eval (Flags.logic .q u39.regs.rax u39.undefBit.1 u39.flags) = _
    rw [value,Quic.RxLimits.X86_64.logic_e]
  have path := ((r38.append r39).append r40)
  let dest := if off = 0 then 253 else 169
  let t := {u40 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value,⟨active.ptr,active.count⟩⟩
  have eq : op7454 u40 = t := by
    unfold op7454 t dest
    rw [bit,p40.pc]
    by_cases h : off = 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 167 + 2 + 84 =
          a.b.entry + 253 := by unfold buffers; bv_omega
      simp only [h,decide_true,if_true,dst,Cpu.setRipChecked,reset_pc e]
      rfl
    · simp only [h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p38.pc,p39.pc,p40.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega] at path
  exact path

theorem reply_scope (e : Loaded load a) : Scoped os.profile a.b (replyLog a.b) := by
  have cell := output_cell e
  rw [output_addr a.b os] at cell
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 159) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 167) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnStreamWrite.X86_64
