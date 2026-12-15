import Proofs.QuicConnDeadlineX86_64Stack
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

def a1 : Cpu :=
  {c.s with regs := {c.s.regs with rsp := c.d.base+40}, mem := spill c c.s.mem 40 c.s.regs.rbx,rip := c.d.entry+1}
def a2 : Cpu :=
  {a1 c with regs := {(a1 c).regs with rsp := c.d.base+32}, mem := spill c (a1 c).mem 32 c.s.regs.rbp,rip := c.d.entry+2}
def a3 : Cpu :=
  {a2 c with regs := {(a2 c).regs with rsp := c.d.base+24}, mem := spill c (a2 c).mem 24 c.s.regs.r12,rip := c.d.entry+4}
def a4 : Cpu :=
  {a3 c with regs := {(a3 c).regs with rsp := c.d.base+8}, flags := Flags.sub .q (c.d.base+24) 16 c.s.flags,rip := c.d.entry+8}
def a5 : Cpu := {a4 c with regs := {(a4 c).regs with rbx := c.d.conn},rip := c.d.entry+11}
def a6 : Cpu := {a5 c with regs := {(a5 c).regs with rbp := c.d.node},rip := c.d.entry+14}
def a7 : Cpu := {a6 c with regs := {(a6 c).regs with r12 := c.d.wake},rip := c.d.entry+17}

theorem original : Kept c c.s := MemoryFrame.refl _ _
theorem stacked1 : Kept c (a1 c) := spillFrame c c.s.mem c.s.regs.rbx 40 (by decide)
theorem stacked2 : Kept c (a2 c) := (stacked1 c).trans (spillFrame c (a1 c).mem c.s.regs.rbp 32 (by decide))
theorem stacked3 : Kept c (a3 c) := (stacked2 c).trans (spillFrame c (a2 c).mem c.s.regs.r12 24 (by decide))

theorem push0 : Route c c.s [(c.d.entry+0,none,some (c.d.base+40,8))] (a1 c) := by
  have pc : c.s.rip = c.d.entry+0 := by rw [c.pc];simp
  have sp : c.s.regs.rsp - 8#64 = c.d.base+40 := by rw [c.sp];bv_omega
  refine tick (i := 0) (op := ⟨.push .q (.reg .rbx),1⟩)
    (by decide) pc c.live (original c) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · change (c.s.rip,none,some (c.s.regs.rsp-8#64,8)) = (_ : Obs)
    rw [pc,sp]
  · have live : c.s.ms = none := c.live
    simp [a1,spill,atByte,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.push,Cpu.writeMem,
      Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,
      pc,sp,BitVec.add_assoc] <;> rfl
  · intro a w eq;cases eq;exact localFit c (i := 40) (by decide)

theorem push1 : Route c (a1 c) [(c.d.entry+1,none,some (c.d.base+32,8))] (a2 c) := by
  have pc : (a1 c).rip = c.d.entry+1 := by rfl
  have sp : (a1 c).regs.rsp - 8#64 = c.d.base+32 := by change c.d.base+40-8#64 = _;bv_omega
  refine tick (i := 1) (op := ⟨.push .q (.reg .rbp),1⟩)
    (by decide) pc c.live (stacked1 c) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((a1 c).rip,none,some ((a1 c).regs.rsp-8#64,8)) = (_ : Obs)
    rw [pc,sp]
  · have live : (a1 c).ms = none := c.live
    simp [a2,spill,atByte,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.push,Cpu.writeMem,
      Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,
      pc,sp,BitVec.add_assoc] <;> rfl
  · intro a w eq;cases eq;exact localFit c (i := 32) (by decide)

theorem push2 : Route c (a2 c) [(c.d.entry+2,none,some (c.d.base+24,8))] (a3 c) := by
  have pc : (a2 c).rip = c.d.entry+2 := by rfl
  have sp : (a2 c).regs.rsp - 8#64 = c.d.base+24 := by change c.d.base+32-8#64 = _;bv_omega
  refine tick (i := 2) (op := ⟨.push .q (.reg .r12),2⟩)
    (by decide) pc c.live (stacked2 c) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((a2 c).rip,none,some ((a2 c).regs.rsp-8#64,8)) = (_ : Obs)
    rw [pc,sp]
  · have live : (a2 c).ms = none := c.live
    simp [a3,spill,atByte,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.push,Cpu.writeMem,
      Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,
      pc,sp,BitVec.add_assoc] <;> rfl
  · intro a w eq;cases eq;exact localFit c (i := 24) (by decide)

theorem reserve : Route c (a3 c) [(c.d.entry+4,none,none)] (a4 c) := by
  refine quiet (i := 3) (op := ⟨.bin .sub .q (.reg .rsp) (.imm 16),4⟩) (by decide)
    rfl c.live (stacked3 c) rfl rfl ?_
  have h : c.d.base + 24#64 - 16#64 = c.d.base + 8#64 := by bv_omega
  simp [a4,a3,a2,a1,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Regs.get,Regs.set,
    Value.trunc,Size.mask,mask,BitVec.add_assoc,Flags.subResult,h] <;> rfl

theorem live4 : (a4 c).ms = none := by simp only [a4,a3];exact c.live
theorem frame4 : Kept c (a4 c) := by
  change MemoryFrame c.d.writable c.s.mem (a4 c).mem
  simp only [a4]
  exact stacked3 c

theorem move4 : Route c (a4 c) [(c.d.entry+8,none,none)] (a5 c) := by
  refine quiet (i := 4) (op := ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩)
    (by decide) rfl (live4 c) (frame4 c) rfl rfl ?_
  have input : (a4 c).regs.rdi = c.d.conn := by simp only [a4,a3,a2,a1];exact c.conn
  have pc : (a4 c).rip = c.d.entry+8 := rfl
  simp [a5,input,pc,step,Cpu.stopped,live4 c,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
    Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,c.conn,c.node,c.wakePtr] <;> rfl

theorem live5 : (a5 c).ms = none := by simp only [a5,a4,a3];exact c.live
theorem frame5 : Kept c (a5 c) := by
  change MemoryFrame c.d.writable c.s.mem (a5 c).mem
  simp only [a5,a4]
  exact stacked3 c

theorem move5 : Route c (a5 c) [(c.d.entry+11,none,none)] (a6 c) := by
  refine quiet (i := 5) (op := ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩)
    (by decide) rfl (live5 c) (frame5 c) rfl rfl ?_
  have input : (a5 c).regs.rsi = c.d.node := by simp only [a5,a4,a3,a2,a1];exact c.node
  have pc : (a5 c).rip = c.d.entry+11 := rfl
  simp [a6,input,pc,step,Cpu.stopped,live5 c,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
    Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,c.conn,c.node,c.wakePtr] <;> rfl

theorem live6 : (a6 c).ms = none := by simp only [a6,a5,a4,a3];exact c.live
theorem frame6 : Kept c (a6 c) := by
  change MemoryFrame c.d.writable c.s.mem (a6 c).mem
  simp only [a6,a5,a4]
  exact stacked3 c

theorem move6 : Route c (a6 c) [(c.d.entry+14,none,none)] (a7 c) := by
  refine quiet (i := 6) (op := ⟨.mov .q (.reg .r12) (.reg .rdx),3⟩)
    (by decide) rfl (live6 c) (frame6 c) rfl rfl ?_
  have input : (a6 c).regs.rdx = c.d.wake := by simp only [a6,a5,a4,a3,a2,a1];exact c.wakePtr
  have pc : (a6 c).rip = c.d.entry+14 := rfl
  simp [a7,input,pc,step,Cpu.stopped,live6 c,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
    Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,c.conn,c.node,c.wakePtr] <;> rfl

theorem live7 : (a7 c).ms = none := by simp only [a7,a6,a5,a4,a3];exact c.live
theorem frame7 : Kept c (a7 c) := by
  change MemoryFrame c.d.writable c.s.mem (a7 c).mem
  simp only [a7,a6,a5,a4]
  exact stacked3 c

theorem setup : Route c c.s ((block c.d.toArgs 8).take 7) (a7 c) :=
  .cons (push0 c) (.cons (push1 c) (.cons (push2 c) (.cons (reserve c)
    (.cons (move4 c) (.cons (move5 c) (move6 c))))))

theorem prepared : Flow c (a7 c) (c.d.entry+17) c.d.prior := by
  refine ⟨⟨frame7 c,live7 c,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  all_goals try solve | simp only [HeapFree.X86_64.ambient,a7,a6,a5,a4,a3,a2,a1,Flags.sub,Flags.subResult] <;> rfl
  · change peek c (a3 c).mem 24 = _
    simp (disch := decide) only [a3,a2,a1,peekSelf,peekOther]
  · change peek c (a3 c).mem 32 = _
    simp (disch := decide) only [a3,a2,a1,peekSelf,peekOther]
  · change peek c (a3 c).mem 40 = _
    simp (disch := decide) only [a3,a2,a1,peekSelf,peekOther]
  · change peek c (a3 c).mem 48 = _
    simp (disch := decide) only [a3,a2,a1,peekSelf,peekOther]
    exact c.link
  · change (a3 c).mem.readSize .q c.d.wake = _
    simp (disch := decide) only [a3,a2,a1,wakeOther,c.prior]

end Quic.ConnDeadline.X86_64
