import Proofs.QuicOnCloseX86_64Reason

namespace Quic.OnClose.X86_64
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

set_option linter.unusedSimpArgs false
variable (c)

theorem closeDestination : c.d.entry+88+(-34088) = c.d.close.base := by
  rw [closeTarget,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.X86_64.OS.profile,Linked.entry,Linked.transition] <;> bv_omega

theorem closeResume : c.d.close.returnPC = c.d.entry+88 := by
  rw [ConnClose.Linked.Load.returnPC,closeCall]
  cases os <;> change c.d.entry+83+5 = _ <;> rw [BitVec.add_assoc] <;> rfl

def slotArg (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := c.d.clock},rip := c.d.entry+71}
def requestArg (s : Cpu) : Cpu :=
  {(slotArg c s) with regs := {(slotArg c s).regs with rdx := c.d.event},rip := c.d.entry+76}
def errorArg (s : Cpu) : Cpu :=
  {(requestArg c s) with regs := {(requestArg c s).regs with rdx := c.d.codeWord},flags := Flags.add .q c.d.event 24 s.flags,rip := c.d.entry+80}
def reasonArg (s : Cpu) : Cpu :=
  {(errorArg c s) with regs := {(errorArg c s).regs with rcx := c.d.base},rip := c.d.entry+83}
def forward (s : Cpu) : Cpu :=
  {reasonArg c s with regs := {(reasonArg c s).regs with rsp := c.d.d.b.low+16},mem := s.mem.writeSize .q (c.d.d.b.low+16) (c.d.entry+88),rip := c.d.close.base}

def argsTrace : List Obs :=
  [(c.d.entry+64,none,none),
   (c.d.entry+71,some (c.d.base+8,8),none),
   (c.d.entry+76,none,none),
   (c.d.entry+80,none,none),
   (c.d.entry+83,none,some (c.d.d.b.low+16,8))]

theorem argsRun (f : Kept c s) (pc : s.rip = c.d.entry+64) (live : s.ms = none)
    (sp : s.regs.rsp = c.d.base) (state : s.regs.rbx = c.d.d.b.state)
    (event : s.mem.readSize .q (c.d.base+8) = c.d.event) (canon : canonical c.d.close.base = true) :
    Route c s (argsTrace c) (forward c s) := by
  have a : Route c s [(c.d.entry+64,none,none)] (slotArg c s) := by
    refine quiet (i := 16) (op := ⟨.lea .q .rsi {base := some .rbx,disp := 208},7⟩)
      (by decide) pc live f rfl rfl ?_
    simp [slotArg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.getReg,
        Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,sp,state,Data.clock,Data.codeWord,Flags.addResult] <;> rfl
  have b : Route c (slotArg c s) [(c.d.entry+71,some (c.d.base+8,8),none)] (requestArg c s) := by
    refine tick (i := 17) (op := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp,disp := 8}),5⟩)
      (by decide) rfl live f rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,Ea.addr,Ea.offset,Regs.get,slotArg,sp]
    · simp [slotArg,requestArg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.getReg,
        Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,sp,state,Data.clock,Data.codeWord,Flags.addResult]
      all_goals erw [event]
    · intro a w h;cases h
      exact .inl (c.loans.localRead (i := 8) (by cases os <;> decide))
  have d : Route c (requestArg c s) [(c.d.entry+76,none,none)] (errorArg c s) := by
    refine quiet (i := 18) (op := ⟨.bin .add .q (.reg .rdx) (.imm 24),4⟩)
      (by decide) rfl live f rfl rfl ?_
    simp [slotArg,requestArg,errorArg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.getReg,
        Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,sp,state,Data.clock,Data.codeWord,Flags.addResult] <;> rfl
  have e : Route c (errorArg c s) [(c.d.entry+80,none,none)] (reasonArg c s) := by
    refine quiet (i := 19) (op := ⟨.mov .q (.reg .rcx) (.reg .rsp),3⟩)
      (by decide) rfl live f rfl rfl ?_
    simp [slotArg,requestArg,errorArg,reasonArg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.getReg,
        Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,sp,state,Data.clock,Data.codeWord,Flags.addResult] <;> rfl
  refine .cons a (.cons b (.cons d (.cons e (tick (i := 20) (op := ⟨.call (.rel (-34088)),5⟩)
    (by decide) rfl live f rfl ?_ ?_ (fun _ _ h => by cases h) ?_))))
  · change (_,_,some (s.regs.rsp-8,8)) = _;rw [sp,stackArg];rfl
  · have ptr : (reasonArg c s).regs.rsp - 8#64 = c.d.d.b.low+16 := by
      change s.regs.rsp-8 = _;rw [sp,stackArg]
    have nx : (reasonArg c s).rip + 5#64 = c.d.entry+88 := by
      change c.d.entry+83+5 = _;rw [BitVec.add_assoc];rfl
    have ms : (reasonArg c s).ms = none := live
    have dest : c.d.entry + 88#64 + 18446744073709517528#64 = c.d.close.base := by have := closeDestination c;bv_omega
    simp [step,Cpu.stopped,ms,dest,canon,Cpu.push,Cpu.setReg,Cpu.setRip,forward,Value.writeView,
      Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,ptr,nx,mask] <;> rfl
  · intro a w h;cases h
    exact .inl (stackFit c)

end Quic.OnClose.X86_64
