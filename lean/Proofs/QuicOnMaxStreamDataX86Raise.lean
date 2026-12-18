import Proofs.QuicOnMaxStreamDataX86Post


namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem raise_credit (e : Loaded load a) (h : Resolved a s)
    (c : Tested a s 28) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (raiseLog (buffers a) (location a.input)) s t ∧ Updated a t := by
  have f := field a.input e.geometry nz
  have old := before a.input f (mem := bytes s.mem) h.arena
  have b := c.base
  have p0 := b.atPC c.pc
  let u := op4801d9 s
  have r0 : Runs a _ s u := site10 e p0
  have p1 : At a u 31 := by
    refine ⟨?_,b.live,b.frame⟩
    change s.rip+3 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ptr : u.regs.rcx + 120 = location a.input := by
    change s.regs.rcx + s.regs.rbx + 120 = _
    rw [c.state,c.slot,BitVec.add_comm (selected a.input)]
    rfl
  let v := op488b5178 u
  have r1 : Runs a _ u v := site11 e p1
  have p2 : At a v 35 := by
    refine ⟨?_,b.live,b.frame⟩
    change u.rip+4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have prev : v.regs.rdx = BitVec.ofNat 64 (previous a.input) := by
    change s.mem.readSize .q (u.regs.rcx + 120) = _
    rw [ptr,read_word _ _ f.fit,old]
  have limit : v.regs.r12 = BitVec.ofNat 64 a.input.maximum.val := c.maximum
  let w := op4c39e2 v
  have r2 : Runs a _ v w := site12 e p2
  have p3 : At a w 38 := by
    refine ⟨?_,b.live,b.frame⟩
    change v.rip+3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let z := op490f42d4 w
  have r3 : Runs a _ w z := site13 e p3
  have p4 : At a z 42 := by
    refine ⟨?_,b.live,b.frame⟩
    change w.rip+4 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have dest : z.regs.rcx + 120 = location a.input := ptr
  have value : z.regs.rdx = chosen a.input := by
    change (if Cc.b.eval (Flags.sub .q v.regs.rdx v.regs.r12 v.flags) then v.regs.r12 else v.regs.rdx) = _
    simp only [Quic.RxLimits.X86_64.cmp_b,limit,prev,decide_eq_true_eq]
    exact select_credit a.input
  let t := op48895178 z
  have r4 : Runs a _ z t := site14 e p4
  have store : t.mem = s.mem.writeSize .q (location a.input) (chosen a.input) := by
    rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input) (chosen a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e b.frame (.inl f.scope) store
  obtain ⟨spill,same,code,offset⟩ := stored e h nz b.spill mem
  have path := ((((r0.append r1).append r2).append r3).append r4)
  refine ⟨t,?_,⟨frame,fun _ _ => rfl,spill,b.live,b.ambient,b.r13,b.r14,b.r15,b.sp⟩,
    ?_,c.status,same,code,offset⟩
  · simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc,p4.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,ptr,dest] at path
    exact path
  · change z.rip+4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl

end Quic.OnMaxStreamData.X86_64
