import Proofs.QuicOnCloseX86_64Gate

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

def mark (w : Address) := w ||| 1024

def setFlag : Instr := ⟨.bin .or .q (.mem {base := some .rdi,disp := 72}) (.imm 1024),8⟩

theorem setEffect (s : Cpu) (live : s.ms = none) :
    let a := s.regs.rdi+72
    let t := step setFlag s
    t.mem = s.mem.writeSize .q a (s.mem.readSize .q a ||| 1024) ∧ t.regs = s.regs ∧
      t.ms = none ∧ t.rip = s.rip+8 ∧ HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [setFlag,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.readMem,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Cpu.undefBit,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Regs.set,Value.trunc,Value.writeView,Flags.logic,
    Flags.fromResult,Size.mask,HeapFree.X86_64.ambient,full]

def written (t : Cpu) := step setFlag (gated c t)
def changesTrace : List Obs := [(c.d.entry+48,some (c.d.flagAddr,8),some (c.d.flagAddr,8))]

theorem writeRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) (okState : c.d.selected.state.toNat < 3) :
    Route c (gated c t) (changesTrace c) (written c t) ∧
    (written c t).mem = t.mem.writeSize .q c.d.flagAddr (mark (c.d.flags c.d.d.v.answer)) ∧
    (written c t).regs = (gated c t).regs ∧ (written c t).ms = none ∧
    (written c t).rip = c.d.entry+56 ∧
    HeapFree.X86_64.ambient (written c t) = HeapFree.X86_64.ambient t := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have f := Private.kept (after c h)
  have live : (gated c t).ms = none := abi.1
  have pos : (gated c t).rip = c.d.entry+48 := if_pos okState
  have di : (gated c t).regs.rdi = c.d.conn := rfl
  have a : Route c (gated c t) (changesTrace c) (written c t) := by
    refine tick (i := 14) (op := setFlag) (by decide) pos live f rfl ?_ rfl ?_ ?_
    · simp [observe,setFlag,Ea.addr,Ea.offset,Scale.toVal,Regs.get,di,pos,Data.flagAddr,Data.conn]
    · intro x n e;cases e;exact .inr ⟨yes,.inl rfl,rfl⟩
    · intro x n e;cases e;exact .inr ⟨yes,.inl rfl,rfl⟩
  obtain ⟨mem,regs,running,pc,env⟩ := setEffect (gated c t) live
  refine ⟨a,?_,regs,running,?_,env⟩
  · rw [di] at mem
    change (written c t).mem = t.mem.writeSize .q c.d.flagAddr
      (t.mem.readSize .q c.d.flagAddr ||| 1024) at mem
    rw [flagValue c h yes] at mem
    exact mem
  · rw [pos,BitVec.add_assoc] at pc
    exact pc

end Quic.OnClose.X86_64
