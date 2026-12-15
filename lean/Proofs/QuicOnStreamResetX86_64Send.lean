import Proofs.QuicOnStreamResetX86_64Branch
import Proofs.QuicOnStreamResetX86_64Dispatch

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
variable (c)


theorem resetTarget : c.d.entry + 57 + 7 = c.d.reset.actualEntry := by
  rw [c.d.reset.entryIdentity,c.d.resetOrigin,c.d.resetSlide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.X86_64.OS.profile,Linked.entry,Linked.cleanup] <;> bv_omega

theorem resetLink : c.d.buffers.ret = c.d.entry + 57 := by
  change atByte c.d.reset.actualCall os.profile.callLength = _
  rw [resetCall]
  cases os <;> change c.d.entry+52+5 = _ <;> rw [BitVec.add_assoc] <;> rfl

theorem resetStack : c.d.buffers.sp = c.d.d.b.low + 16 := by
  have k : c.d.buffers.sp = c.d.base-8 := by cases os <;> rfl
  rw [k,stackArg]

def argState (t : Cpu) : Cpu :=
  {tested c t with regs := {(tested c t).regs with rdi := c.d.d.b.state},rip := c.d.entry+40}
def argOffset (t : Cpu) : Cpu :=
  {argState c t with regs := {(argState c t).regs with rsi := c.d.base},rip := c.d.entry+43}
def argEvent (t : Cpu) : Cpu :=
  {argOffset c t with regs := {(argOffset c t).regs with rdx := c.d.event},rip := c.d.entry+48}
def argError (t : Cpu) : Cpu :=
  {argEvent c t with regs := {(argEvent c t).regs with rdx := c.d.event+24}, flags := Flags.add .q c.d.event 24 (argEvent c t).flags,rip := c.d.entry+52}
def send (t : Cpu) : Cpu :=
  {argError c t with regs := {(argError c t).regs with rsp := c.d.d.b.low+16}, mem := t.mem.writeSize .q (c.d.d.b.low+16) (c.d.entry+57),rip := c.d.reset.actualEntry}
def sendTrace : List Obs := [(c.d.entry+37,none,none),(c.d.entry+40,none,none),
  (c.d.entry+43,some (c.d.base+8,8),none),(c.d.entry+48,none,none),
  (c.d.entry+52,none,some (c.d.d.b.low+16,8))]

theorem returnSlot (t : Cpu) :
    MemoryFrame (c.d.d.b.stack os.profile).Contains t.mem (send c t).mem := by
  refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+57) ?_
  intro j hj
  have h := c.loans.stack
  have n : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
  simp only [Data.stack,n] at h
  unfold Region.Contains
  rw [n]
  change c.d.d.b.low.toNat ≤ (atByte (atByte c.d.d.b.low 16) j).toNat ∧
    (atByte (atByte c.d.d.b.low 16) j).toNat < c.d.d.b.low.toNat+24
  rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
  omega

theorem savedAgain (t : Cpu) {i : Nat} (fit : i+8 ≤ 32) :
    (send c t).mem.readSize .q (atByte c.d.base i) = t.mem.readSize .q (atByte c.d.base i) := by
  apply (returnSlot c t).read64
  intro j hj
  have hb := c.loans.baseNat
  have ht := c.loans.stack
  have sz : ownSize os.profile = 32 := by cases os <;> rfl
  simp only [Data.stack,sz] at ht
  change ¬ (c.d.d.b.stack os.profile).Contains (atByte (atByte c.d.base i) j)
  unfold Region.Contains
  rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
  simp only [Lookup.Buffers.stack] at hb ⊢
  omega

theorem privateSend (h : Back c t es) : Private c (send c t) :=
  (after c h).trans ((returnSlot c t).weaken fun _ hit => c.loans.childIn.sub hit)

theorem sendRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    Route c (tested c t) (sendTrace c) (send c t) ∧ Arrival c.d (send c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have sp := framePtr c h
  have f := Private.kept (after c h)
  have atTest : (tested c t).rip = c.d.entry+37 := by change splitPC c = _;rw [splitPC,if_neg yes]
  have bx : (tested c t).regs.rbx = c.d.d.b.state := abi.2.2.2.2 .rbx (.inl rfl)
  have running : (tested c t).ms = none := abi.1
  have a : Route c (tested c t) [(c.d.entry+37,none,none)] (argState c t) := by
    refine quiet (i := 11) (op := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩)
      (by decide) atTest running f rfl rfl ?_
    simp [argState,step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
      Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,bx,atTest]
  have b : Route c (argState c t) [(c.d.entry+40,none,none)] (argOffset c t) := by
    have live : (argState c t).ms = none := running
    have ptr : (argState c t).regs.rsp = c.d.base := sp
    refine quiet (i := 12) (op := ⟨.mov .q (.reg .rsi) (.reg .rsp),3⟩)
      (by decide) rfl live f rfl rfl ?_
    have pc : (argState c t).rip = c.d.entry+40 := rfl
    simp [argOffset,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
      Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,ptr,pc]
  have d : Route c (argOffset c t) [(c.d.entry+43,some (c.d.base+8,8),none)] (argEvent c t) := by
    have live : (argOffset c t).ms = none := running
    have ptr : (argOffset c t).regs.rsp = c.d.base := sp
    have pc : (argOffset c t).rip = c.d.entry+43 := rfl
    have read : (argOffset c t).mem.readSize .q (c.d.base+8#64) = c.d.event := (reloaded c h).2.2
    refine tick (i := 13) (op := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp,disp := 8}),5⟩)
      (by decide) rfl live f rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,Ea.addr,Ea.offset,Regs.get,pc,ptr]
    · simp [argEvent,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,ptr,read]
    · intro v w eq;cases eq;exact .inl (c.loans.localRead (i := 8) (by cases os <;> decide))
  have e : Route c (argEvent c t) [(c.d.entry+48,none,none)] (argError c t) := by
    have live : (argEvent c t).ms = none := running
    have arg : (argEvent c t).regs.rdx = c.d.event := rfl
    have pc : (argEvent c t).rip = c.d.entry+48 := rfl
    refine quiet (i := 14) (op := ⟨.bin .add .q (.reg .rdx) (.imm 24),4⟩)
      (by decide) rfl live f rfl rfl ?_
    simp [argError,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.setFlags,
      Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,BitVec.add_assoc,pc,arg,Flags.addResult]
  obtain ⟨links,z⟩ := c.services _ (privateSend c h)
  have g : Route c (argError c t) [(c.d.entry+52,none,some (c.d.d.b.low+16,8))] (send c t) := by
    have live : (argError c t).ms = none := running
    have ptr : (argError c t).regs.rsp-8#64 = c.d.d.b.low+16 := by
      change t.regs.rsp-8 = _;rw [sp,stackArg]
    have canonicalReset : canonical c.d.reset.actualEntry = true :=
      (z.codeExecutable _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 69 <;> decide)⟩).2
    have nx : (argError c t).rip+5#64 = c.d.entry+57 := by
      change c.d.entry+52+5 = _;rw [BitVec.add_assoc];rfl
    have dest : c.d.entry+57#64+7#64 = c.d.reset.actualEntry := resetTarget c
    refine tick (i := 15) (op := ⟨.call (.rel 7),5⟩)
      (by decide) rfl live f rfl ?_ ?_ (fun _ _ h => by cases h) ?_
    · change (_,_,some ((argError c t).regs.rsp-8#64,8)) = _;rw [ptr];rfl
    · simp [step,Cpu.stopped,live,dest,canonicalReset,Cpu.push,Cpu.setReg,Cpu.setRip,
        send,Value.writeView,Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,ptr,nx,mask] <;> rfl
    · intro v w hit;cases hit;exact .inl (stackFit c)
  refine ⟨.cons a (.cons b (.cons d (.cons e g))),rfl,(resetStack c).symm,rfl,
    (outputEq c).symm,rfl,running,?_,?_,?_,links,z⟩
  · rw [resetStack,resetLink]
    exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
  · have dir := congrArg Prod.fst abi.2.2.2.1
    change t.flags.df = c.s.flags.df at dir
    exact dir.trans c.direction
  · have fit := c.loans.stack
    have size : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
    simp only [Data.stack,size] at fit
    have align : c.d.d.b.low.toNat % 16 = 8 := c.d.d.valid.aligned.2.2.trans (by cases os <;> rfl)
    change (atByte c.d.d.b.low 16).toNat % 16 = 8
    rw [disp (by omega)];omega

end Quic.OnStreamReset.X86_64
