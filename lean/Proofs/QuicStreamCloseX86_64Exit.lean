import Proofs.QuicStreamCloseX86_64Return

namespace Quic.StreamClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 1650000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
variable (c)

def restore (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+16}, flags := Flags.add .q s.regs.rsp 16 s.flags, rip := s.rip+4}
def pop (s : Cpu) : Cpu :=
  {restore s with regs := {(restore s).regs with rsp := c.d.base+24, rbx := c.s.regs.rbx}, rip := c.d.entry+43}
def finish (s : Cpu) : Cpu :=
  {pop c s with regs := {(pop c s).regs with rsp := (pop c s).regs.rsp+8}, rip := c.d.ret}
def ending : List Obs :=
  [(c.d.entry+38,none,none),(c.d.entry+42,some (c.d.base+16,8),none),
    (c.d.entry+43,some (c.d.base+24,8),none)]

theorem popEffect (u : Cpu) (live : u.ms = none) (sp : u.regs.rsp = c.d.base+16#64)
    (pc : u.rip = c.d.entry+42#64) (rb : u.mem.readSize .q (c.d.base+16#64) = c.s.regs.rbx) :
    step ⟨.pop .q (.reg .rbx),1⟩ u =
      {u with regs := {u.regs with rsp := c.d.base+24,rbx := c.s.regs.rbx},rip := c.d.entry+43} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,mask,Value.writeView,Regs.set,Regs.get,
    pc,sp,rb,BitVec.add_assoc]

theorem retEffect (u : Cpu) (live : u.ms = none) (link : u.mem.readSize .q u.regs.rsp = c.d.ret) :
    step ⟨.ret,1⟩ u = {u with regs := {u.regs with rsp := u.regs.rsp+8},rip := c.d.ret} := by
  have e := Rd8.X86_64.ret u live (link.symm ▸ c.canonicalReturn)
  rw [link] at e;exact e

theorem launchAmbient : HeapFree.X86_64.ambient (launch c) = HeapFree.X86_64.ambient c.s := by
  simp only [HeapFree.X86_64.ambient,launch,outArg,stateArg,handleArg,saveArg,subSp,start,
    Flags.sub,Flags.fromResult]

theorem exitAmbient (s : Cpu) : HeapFree.X86_64.ambient (finish c s) = HeapFree.X86_64.ambient s := by
  simp only [HeapFree.X86_64.ambient,finish,pop,restore,Flags.add,Flags.fromResult]

theorem savedRegs (s t : Cpu) (regs : s.regs = (pair c t).regs)
    (prev : ∀ g, HeapAlloc.X86_64.preserved g → t.regs.get g = (launch c).regs.get g) :
    ∀ g, HeapAlloc.X86_64.preserved g → (finish c s).regs.get g = c.s.regs.get g := by
  intro g hg
  have same := prev g hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  all_goals
    simp only [finish,pop,restore,regs,pair,launch,outArg,stateArg,handleArg,saveArg,subSp,start,Regs.get] at same ⊢
    exact same

theorem exitABI (h : Back c t es) (r : Returning c t s) :
    ABI c (finish c s) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  refine ⟨r.live,rfl,?_,?_,savedRegs c s t r.regs abi.2.2.2.2⟩
  · rw [c.sp];rfl
  · exact (exitAmbient c s).trans (r.ambient.trans (abi.2.2.2.1.trans (launchAmbient c)))

theorem exitRun (h : Back c t es) (r : Returning c t s) :
    Route c s (ending c) (finish c s) ∧ ABI c (finish c s) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have f := Returning.kept c r h
  have sp : s.regs.rsp = c.d.base := by rw [r.regs];exact framePtr c (t := t) h
  have rsp : (restore s).regs.rsp = c.d.base+16 := by change s.regs.rsp+16 = _;rw [sp]
  have live := r.live
  have a : Route c s [(c.d.entry+38,none,none)] (restore s) := by
    refine quiet (i := 11) (op := ⟨.bin .add .q (.reg .rsp) (.imm 16),4⟩)
      (by decide) r.pc live f rfl rfl ?_
    simp [restore,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,mask,Flags.addResult]
  have b : Route c (restore s) [(c.d.entry+42,some (c.d.base+16,8),none)] (pop c s) := by
    have rip : (restore s).rip = c.d.entry+42 := by
      change s.rip+4 = _;rw [r.pc,BitVec.add_assoc];rfl
    have rb : (restore s).mem.readSize .q (c.d.base+16#64) = c.s.regs.rbx :=
      (savedAgain c r.changedMem (i := 16) (by decide)).trans (reloaded c h).1
    refine tick (i := 12) (op := ⟨.pop .q (.reg .rbx),1⟩) (by decide) rip live f rfl
      ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change ((restore s).rip,some ((restore s).regs.rsp,8),none) = (_ : Obs)
      rw [rip,rsp]
    · exact popEffect c (restore s) live rsp rip rb
    · intro x w eq
      cases eq
      exact .inl (c.loans.localRead (i := 16) (by decide))
  have d : Route c (pop c s) [(c.d.entry+43,some (c.d.base+24,8),none)] (finish c s) := by
    have link : (pop c s).mem.readSize .q (pop c s).regs.rsp = c.d.ret := by
      change s.mem.readSize .q (atByte c.d.base 24) = _
      exact (savedAgain c r.changedMem (i := 24) (by decide)).trans (reloaded c h).2
    refine tick (i := 13) (op := ⟨.ret,1⟩) (by decide) rfl live f rfl rfl ?_ ?_
      (fun _ _ bad => by cases bad)
    · exact retEffect c (pop c s) live link
    · intro x w eq;cases eq;exact .inl (c.loans.localRead (i := 24) (by decide))
  exact ⟨.cons a (.cons b d),exitABI c h r⟩

end Quic.StreamClose.X86_64
