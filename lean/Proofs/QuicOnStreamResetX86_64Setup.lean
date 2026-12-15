import Proofs.QuicOnStreamResetX86_64Admit

namespace Quic.OnStreamReset.X86_64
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

theorem destination : c.d.entry+23+5+(-46988) = c.d.d.b.entry := by
  rw [← c.d.d.pc,c.d.d.l.entryIdentity,c.d.d.origin,c.d.slide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.X86_64.OS.profile,Linked.entry,Lookup.Linked.entry] <;> bv_omega

theorem baseEq : c.d.base = c.d.d.b.low+24 := by cases os <;> rfl
theorem outputEq : c.d.d.b.output = c.d.base := by
  rw [c.loans.out];cases os <;> exact BitVec.add_zero _
theorem stackArg : c.d.base-8 = c.d.d.b.low+16 := by rw [baseEq];bv_omega

def start : Cpu :=
  {c.s with regs := {c.s.regs with rsp := c.d.base+16}, mem := c.s.mem.writeSize .q (c.d.base+16) c.s.regs.rbx,rip := c.d.entry+1}
def subSp : Cpu :=
  {start c with regs := {(start c).regs with rsp := c.d.base}, flags := Flags.sub .q (c.d.base+16) 16 c.s.flags,rip := c.d.entry+5}
def parked : Cpu := {subSp c with mem := (subSp c).mem.writeSize .q (c.d.base+8) c.d.event,rip := c.d.entry+10}
def saveArg : Cpu := {parked c with regs := {(parked c).regs with rbx := c.d.d.b.state},rip := c.d.entry+13}
def handleArg : Cpu := {saveArg c with regs := {(saveArg c).regs with rsi := c.d.event+16},rip := c.d.entry+17}
def stateArg : Cpu := {handleArg c with regs := {(handleArg c).regs with rdi := c.d.d.b.state},rip := c.d.entry+20}
def outArg : Cpu := {stateArg c with regs := {(stateArg c).regs with rdx := c.d.base},rip := c.d.entry+23}
def launch : Cpu :=
  {outArg c with regs := {(outArg c).regs with rsp := c.d.d.b.low+16}, mem := (outArg c).mem.writeSize .q (c.d.d.b.low+16) (c.d.entry+28),rip := c.d.d.b.entry}

theorem stackFit : inside c.d.frame (c.d.d.b.low+16) 8 := by
  have h := c.loans.stack
  have sz : ownSize os.profile = 32 := by cases os <;> rfl
  have z : os.profile.stack = 8 := by cases os <;> rfl
  have n : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
  simp only [Data.stack,n,sz] at h
  change inside c.d.frame (atByte c.d.d.b.low 16) 8
  unfold inside
  rw [disp (by omega)]
  simp only [Data.frame,n,z,sz]
  omega

theorem original : Kept c c.s := MemoryFrame.refl _ _
theorem saved : Private c (start c) := by
  refine MemoryFrame.word c.s.mem (c.d.base+16) c.s.regs.rbx ?_
  intro j hj
  apply c.loans.localByte (i := 16) (j := j)
  have sz : ownSize os.profile = 32 := by cases os <;> rfl
  have z : os.profile.stack = 8 := by cases os <;> rfl
  omega

theorem parkedPrivate : Private c (parked c) := by
  refine (saved c).trans (MemoryFrame.word (start c).mem (c.d.base+8) c.d.event ?_)
  intro j hj
  exact c.loans.localByte (i := 8) (j := j) (by cases os <;> change 8+j < 24 <;> omega)

theorem stacked : Private c (launch c) := by
  refine (parkedPrivate c).trans (MemoryFrame.word (parked c).mem (c.d.d.b.low+16) (c.d.entry+28) ?_)
  intro j hj
  have h := stackFit c
  have t := c.loans.frameIn.1
  unfold inside Region.Valid at *
  change c.d.frame.Contains (atByte (c.d.d.b.low+16) j)
  unfold Region.Contains
  rw [disp (by omega)]
  omega

theorem ready : Ready c (launch c) := by
  refine ⟨stacked c,rfl,c.live,rfl,rfl,c.d.handle.symm,(outputEq c).symm,?_,c.direction⟩
  rw [resume]
  exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _

def setup (d : Data p) : List Obs :=
  let idle := fun (i : Address) => (d.entry+i,none,none)
  [(d.entry,none,some (d.base+16,8)),idle 1,(d.entry+5,none,some (d.base+8,8)),idle 10,idle 13,idle 17,idle 20,
    (d.entry+23,none,some (d.d.b.low+16,8))]

theorem mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem run0 : Route c c.s [(c.d.entry,none,some (c.d.base+16,8))] (start c) := by
  have pc : c.s.rip = addr c.d.entry (off ⟨0,by decide⟩) := by
    rw [c.pc];exact (BitVec.add_zero _).symm
  have sp : c.s.regs.rsp - 8#64 = c.d.base+16 := by rw [c.sp];bv_omega
  refine tick (i := 0) (op := ⟨.push .q (.reg .rbx),1⟩)
    (by decide) pc c.live (original c) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · change (c.s.rip,none,some (c.s.regs.rsp-8#64,8)) = (_ : Obs)
    rw [c.pc,sp]
  · simp [start,step,Cpu.stopped,c.live,Op.lockIllegal,Cpu.readOperand,Cpu.push,Cpu.writeMem,
      Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,c.pc,sp]
  · intro a w h
    cases h
    left
    exact c.loans.localFit (i := 16) (by cases os <;> decide)

theorem run1 : Route c (start c) [(c.d.entry+1,none,none)] (subSp c) := by
  refine tick (i := 1) (op := ⟨.bin .sub .q (.reg .rsp) (.imm 16),4⟩) (by decide)
    rfl c.live (Private.kept (saved c)) rfl rfl ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  simp [subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
    Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
    Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
    Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl

theorem run2 : Route c (subSp c) [(c.d.entry+5,none,some (c.d.base+8,8))] (parked c) := by
  refine tick (i := 2) (op := ⟨.mov .q (.mem {base := some .rsp,disp := 8}) (.reg .rdi),5⟩)
    (by decide) rfl c.live (Private.kept (saved c)) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · simp [observe,Ea.addr,Ea.offset,subSp,start,Cpu.getReg,Regs.get,BitVec.add_assoc] <;> rfl
  · simp [parked,subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl
  · intro a w h
    cases h
    exact .inl (c.loans.localFit (i := 8) (by cases os <;> decide))

theorem run3 : Route c (parked c) [(c.d.entry+10,none,none)] (saveArg c) := by
  refine tick (i := 3) (op := ⟨.mov .q (.reg .rbx) (.reg .rsi),3⟩) (by decide)
    rfl c.live (Private.kept (parkedPrivate c)) rfl rfl ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  simp [saveArg,parked,subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
    Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
    Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
    Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl

theorem run4 : Route c (saveArg c) [(c.d.entry+13,none,none)] (handleArg c) := by
  refine tick (i := 4) (op := ⟨.lea .q .rsi {base := some .rdi, disp := 16},4⟩) (by decide)
    rfl c.live (Private.kept (parkedPrivate c)) rfl rfl ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  simp [handleArg,saveArg,parked,subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
    Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
    Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
    Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl

theorem run5 : Route c (handleArg c) [(c.d.entry+17,none,none)] (stateArg c) := by
  refine tick (i := 5) (op := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩) (by decide)
    rfl c.live (Private.kept (parkedPrivate c)) rfl rfl ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  simp [stateArg,handleArg,saveArg,parked,subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
    Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
    Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
    Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl

theorem run6 : Route c (stateArg c) [(c.d.entry+20,none,none)] (outArg c) := by
  refine tick (i := 6) (op := ⟨.mov .q (.reg .rdx) (.reg .rsp),3⟩) (by decide)
    rfl c.live (Private.kept (parkedPrivate c)) rfl rfl ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  simp [outArg,stateArg,handleArg,saveArg,parked,subSp,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
    Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
    Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
    Cpu.writeMem,BitVec.add_assoc,c.event,c.state,Flags.subResult,BitVec.add_sub_cancel] <;> rfl

theorem run7 : Route c (outArg c) [(c.d.entry+23,none,some (c.d.d.b.low+16,8))] (launch c) := by
  refine tick (i := 7) (op := ⟨.call (.rel (-46988)),5⟩) (by decide)
    rfl c.live (Private.kept (parkedPrivate c)) rfl ?_ ?_ (fun _ _ h => by cases h) ?_
  · change (_,_,some (c.d.base-8,8)) = _;rw [stackArg];rfl
  · have a : canonical c.d.d.b.entry = true := c.canon (c.d.d.b.code os.profile .stream)
      (by simp [Data.texts]) _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 48 <;> decide)⟩
    have sp : (outArg c).regs.rsp - 8#64 = c.d.d.b.low+16 := stackArg c
    have nx : (outArg c).rip + 5#64 = c.d.entry+28 := by
      change c.d.entry+23+5 = _;rw [BitVec.add_assoc];rfl
    have live : (outArg c).ms = none := c.live
    have dest : c.d.entry + 28#64 + 18446744073709504628#64 = c.d.d.b.entry := by have := destination c;bv_omega
    simp [step,Cpu.stopped,live,dest,a,Cpu.push,Cpu.setReg,Cpu.setRip,launch,Value.writeView,
      Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,sp,nx,mask] <;> rfl
  · intro a w h
    cases h
    exact .inl (stackFit c)

theorem setupRun : Route c c.s (setup c.d) (launch c) :=
  .cons (run0 c) (.cons (run1 c) (.cons (run2 c) (.cons (run3 c)
    (.cons (run4 c) (.cons (run5 c) (.cons (run6 c) (run7 c)))))))

end Quic.OnStreamReset.X86_64
