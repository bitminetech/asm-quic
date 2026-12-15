import Proofs.QuicCheckEventX86_64Nested

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false
open Quic.Vget.X86_64 (allOnes)

theorem setup24 (h : At c (.last .addr24) s) :
    ∃ z, Route c s [ev c.d.a 130,ev c.d.a 134,save c.d.a 137 (c.d.a.sp-16) 8] z ∧
      Passed c 24 137 z := by
  have pc : s.rip = atByte c.d.a.entry 130 := h.pc
  let q := set s .rdi (atByte c.d.a.event 24) (atByte c.d.a.entry 134)
  let u := set q .rsi c.d.a.output (atByte c.d.a.entry 137)
  let z : Cpu := {u with
    regs := {u.regs with rsp := c.d.a.sp-16}
    mem := u.mem.writeSize .q (c.d.a.sp-16) (atByte c.d.a.entry 137+5)
    rip := c.d.a.entry-48}
  have a : Route c s [ev c.d.a 130] q := by
    refine quiet (i := 35) (op := ⟨.lea .q .rdi {base := some .rdi,disp := 24},4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [q,set,step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,allOnes,Ea.addr,Ea.offset,
      BitVec.add_assoc,h.event,pc,atByte] <;> rfl
  have pq : q.rip = atByte c.d.a.entry 134 := rfl
  have b : Route c q [ev c.d.a 134] u := by
    refine quiet (i := 36) (op := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩)
      (by decide) pq h.running h.kept rfl rfl ?_
    have out : q.regs.rdx = c.d.a.output := h.output
    have live : q.ms = none := h.running
    simp [u,set,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,
      Regs.get,Regs.set,Value.trunc,Size.mask,allOnes,BitVec.add_assoc,out,pq,atByte]
  have pu : u.rip = atByte c.d.a.entry 137 := rfl
  have sp : u.regs.rsp-8#64 = c.d.a.sp-16 := by
    change s.regs.rsp-8#64 = _;rw [h.sp];bv_omega
  have call : Route c u [save c.d.a 137 (c.d.a.sp-16) 8] z := by
    refine tick (i := 37) (op := ⟨.call (.rel (-190)),5⟩)
      (by decide) pu h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · change (u.rip,none,some (u.regs.rsp-8#64,8)) = _
      rw [sp,pu];rfl
    · have canon : canonical (c.d.a.entry-48#64) = true := c.canon (c.d.a.callee os.profile)
        (by simp) _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by rw [calleeWidth];decide)⟩
      have live : u.ms = none := h.running
      have dest : u.rip+5#64+18446744073709551426#64 = c.d.a.entry-48 := by rw [pu];unfold atByte;bv_omega
      simp [step,Cpu.stopped,live,dest,canon,Cpu.push,Cpu.setReg,Cpu.setRip,z,Value.writeView,
        Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,sp,allOnes] <;> rfl
    · intro x n e;cases e;exact .inr ⟨0,by decide,by decide,by simp [atByte]⟩
  have f : Kept c z := h.kept.trans (MemoryFrame.word _ _ _ (fun k hk =>
    .inr (member (r := c.d.a.frame) (frameValid c.d) (i := k) (by change k < 16;omega))))
  refine ⟨z,a.append (b.append call),f,h.running,rfl,h.amb,?_,h.direction,rfl,rfl,rfl,
    Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _⟩
  intro x hx
  apply Eq.trans _ (h.saved x hx)
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem setup32 (h : At c (.last .addr32) s) :
    ∃ z, Route c s [ev c.d.a 160,ev c.d.a 164,save c.d.a 167 (c.d.a.sp-16) 8] z ∧
      Passed c 32 167 z := by
  have pc : s.rip = atByte c.d.a.entry 160 := h.pc
  let q := set s .rdi (atByte c.d.a.event 32) (atByte c.d.a.entry 164)
  let u := set q .rsi c.d.a.output (atByte c.d.a.entry 167)
  let z : Cpu := {u with
    regs := {u.regs with rsp := c.d.a.sp-16}
    mem := u.mem.writeSize .q (c.d.a.sp-16) (atByte c.d.a.entry 167+5)
    rip := c.d.a.entry-48}
  have a : Route c s [ev c.d.a 160] q := by
    refine quiet (i := 44) (op := ⟨.lea .q .rdi {base := some .rdi,disp := 32},4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [q,set,step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,allOnes,Ea.addr,Ea.offset,
      BitVec.add_assoc,h.event,pc,atByte] <;> rfl
  have pq : q.rip = atByte c.d.a.entry 164 := rfl
  have b : Route c q [ev c.d.a 164] u := by
    refine quiet (i := 45) (op := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩)
      (by decide) pq h.running h.kept rfl rfl ?_
    have out : q.regs.rdx = c.d.a.output := h.output
    have live : q.ms = none := h.running
    simp [u,set,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,
      Regs.get,Regs.set,Value.trunc,Size.mask,allOnes,BitVec.add_assoc,out,pq,atByte]
  have pu : u.rip = atByte c.d.a.entry 167 := rfl
  have sp : u.regs.rsp-8#64 = c.d.a.sp-16 := by
    change s.regs.rsp-8#64 = _;rw [h.sp];bv_omega
  have call : Route c u [save c.d.a 167 (c.d.a.sp-16) 8] z := by
    refine tick (i := 46) (op := ⟨.call (.rel (-220)),5⟩)
      (by decide) pu h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · change (u.rip,none,some (u.regs.rsp-8#64,8)) = _
      rw [sp,pu];rfl
    · have canon : canonical (c.d.a.entry-48#64) = true := c.canon (c.d.a.callee os.profile)
        (by simp) _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by rw [calleeWidth];decide)⟩
      have live : u.ms = none := h.running
      have dest : u.rip+5#64+18446744073709551396#64 = c.d.a.entry-48 := by rw [pu];unfold atByte;bv_omega
      simp [step,Cpu.stopped,live,dest,canon,Cpu.push,Cpu.setReg,Cpu.setRip,z,Value.writeView,
        Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,sp,allOnes] <;> rfl
    · intro x n e;cases e;exact .inr ⟨0,by decide,by decide,by simp [atByte]⟩
  have f : Kept c z := h.kept.trans (MemoryFrame.word _ _ _ (fun k hk =>
    .inr (member (r := c.d.a.frame) (frameValid c.d) (i := k) (by change k < 16;omega))))
  refine ⟨z,a.append (b.append call),f,h.running,rfl,h.amb,?_,h.direction,rfl,rfl,rfl,
    Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _⟩
  intro x hx
  apply Eq.trans _ (h.saved x hx)
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.CheckEvent.X86_64
