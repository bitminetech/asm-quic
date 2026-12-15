import Proofs.QuicConnDeadlineX86_64Merge
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 750000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)


set_option linter.unusedSimpArgs false
variable (c)
def restore (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+16}, flags := Flags.add .q s.regs.rsp 16 s.flags, rip := s.rip+4}
theorem popr12 (u : Cpu) (live : u.ms = none) (sp : u.regs.rsp = c.d.base+24#64)
    (pc : u.rip = c.d.entry+182#64) (rb : u.mem.readSize .q (c.d.base+24#64) = c.s.regs.r12) :
    step ⟨.pop .q (.reg .r12),2⟩ u =
      {u with regs := {u.regs with rsp := c.d.base+32,r12 := c.s.regs.r12},rip := c.d.entry+184} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,mask,Value.writeView,Regs.set,Regs.get,
    pc,sp,rb,BitVec.add_assoc]

theorem poprbp (u : Cpu) (live : u.ms = none) (sp : u.regs.rsp = c.d.base+32#64)
    (pc : u.rip = c.d.entry+184#64) (rb : u.mem.readSize .q (c.d.base+32#64) = c.s.regs.rbp) :
    step ⟨.pop .q (.reg .rbp),1⟩ u =
      {u with regs := {u.regs with rsp := c.d.base+40,rbp := c.s.regs.rbp},rip := c.d.entry+185} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,mask,Value.writeView,Regs.set,Regs.get,
    pc,sp,rb,BitVec.add_assoc]

theorem poprbx (u : Cpu) (live : u.ms = none) (sp : u.regs.rsp = c.d.base+40#64)
    (pc : u.rip = c.d.entry+185#64) (rb : u.mem.readSize .q (c.d.base+40#64) = c.s.regs.rbx) :
    step ⟨.pop .q (.reg .rbx),1⟩ u =
      {u with regs := {u.regs with rsp := c.d.base+48,rbx := c.s.regs.rbx},rip := c.d.entry+186} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,mask,Value.writeView,Regs.set,Regs.get,
    pc,sp,rb,BitVec.add_assoc]

theorem retEffect (u : Cpu) (live : u.ms = none) (link : u.mem.readSize .q u.regs.rsp = c.d.ret) :
    step ⟨.ret,1⟩ u = {u with regs := {u.regs with rsp := u.regs.rsp+8},rip := c.d.ret} := by
  have e := Rd8.X86_64.ret u live (link.symm ▸ c.canonicalReturn)
  rw [link] at e;exact e


theorem stackRead {i : Nat} (fit : i+8 ≤ 56) : c.d.readable (atByte c.d.base i) 8 := by
  have h : c.d.stack.size = 56 := by cases os <;> rfl
  exact .inr (.inr (portion c.loans.stackOk (i := i) (n := 8) (by rwa [h])).2)

theorem exitRun {value : Address} (k : Back c s (c.d.entry+178) value) :
    ∃ t, Route c s (block c.d.toArgs 11) t ∧ ABI c t ∧ Frame c t ∧
      t.regs.rax = 0 ∧ t.mem.readSize .q c.d.wake = value := by
  let b0 := restore s
  have rip : b0.rip = c.d.entry+182 := by change s.rip+4 = _;rw [k.pc,BitVec.add_assoc];rfl
  have rsp : b0.regs.rsp = c.d.base+24 := by change s.regs.rsp+16 = _;rw [k.sp,BitVec.add_assoc];rfl
  have a : Route c s [(c.d.entry+178,none,none)] b0 := by
    refine quiet (i := 40) (op := ⟨.bin .add .q (.reg .rsp) (.imm 16),4⟩)
      (by decide) k.pc k.live k.mem rfl rfl ?_
    simp [b0,restore,step,Cpu.stopped,k.live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,mask,Flags.addResult]
  let b1 : Cpu := {b0 with regs := {b0.regs with rsp := c.d.base+32,r12 := c.s.regs.r12},rip := c.d.entry+184}
  have r1 : Route c b0 [(c.d.entry+182,some (c.d.base+24,8),none)] b1 := by
    refine tick (i := 41) (op := ⟨.pop .q (.reg .r12),2⟩) (by decide) rip k.live k.mem rfl
      ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (b0.rip,some (b0.regs.rsp,8),none) = (_ : Obs)
      rw [rip,rsp]
    · exact popr12 c b0 k.live rsp rip k.savedr12
    · intro x w eq;cases eq;exact stackRead c (i := 24) (by decide)
  let b2 : Cpu := {b1 with regs := {b1.regs with rsp := c.d.base+40,rbp := c.s.regs.rbp},rip := c.d.entry+185}
  have r2 : Route c b1 [(c.d.entry+184,some (c.d.base+32,8),none)] b2 := by
    refine tick (i := 42) (op := ⟨.pop .q (.reg .rbp),1⟩) (by decide) rfl k.live k.mem rfl
      rfl ?_ ?_ (fun _ _ bad => by cases bad)
    · exact poprbp c b1 k.live rfl rfl k.savedrbp
    · intro x w eq;cases eq;exact stackRead c (i := 32) (by decide)
  let b3 : Cpu := {b2 with regs := {b2.regs with rsp := c.d.base+48,rbx := c.s.regs.rbx},rip := c.d.entry+186}
  have r3 : Route c b2 [(c.d.entry+185,some (c.d.base+40,8),none)] b3 := by
    refine tick (i := 43) (op := ⟨.pop .q (.reg .rbx),1⟩) (by decide) rfl k.live k.mem rfl
      rfl ?_ ?_ (fun _ _ bad => by cases bad)
    · exact poprbx c b2 k.live rfl rfl k.savedrbx
    · intro x w eq;cases eq;exact stackRead c (i := 40) (by decide)
  let t : Cpu := {b3 with regs := {b3.regs with rsp := b3.regs.rsp+8},rip := c.d.ret}
  have r4 : Route c b3 [(c.d.entry+186,some (c.d.base+48,8),none)] t := by
    refine tick (i := 44) (op := ⟨.ret,1⟩) (by decide) rfl k.live k.mem rfl rfl
      (retEffect c b3 k.live k.savedret) ?_ (fun _ _ bad => by cases bad)
    intro x w eq;cases eq;exact stackRead c (i := 48) (by decide)
  refine ⟨t,.cons a (.cons r1 (.cons r2 (.cons r3 r4))),⟨k.live,rfl,?_,?_,?_⟩,?_,k.zero,k.current⟩
  · rw [c.sp]
  · simpa only [HeapFree.X86_64.ambient,t,b3,b2,b1,b0,restore,Flags.add,Flags.fromResult] using k.ambient
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact k.r13
    · exact k.r14
    · exact k.r15
  · exact k.mem

end Quic.ConnDeadline.X86_64
