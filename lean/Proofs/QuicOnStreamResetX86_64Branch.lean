import Proofs.QuicOnStreamResetX86_64Reload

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

def splitPC := if c.d.d.v.answer = 0 then c.d.entry+57 else c.d.entry+37
def pair (t : Cpu) : Cpu :=
  {t with regs := {t.regs with rcx := c.d.d.v.answer},rip := c.d.entry+32}
def check (t : Cpu) : Cpu :=
  let (af,q) := (pair c t).undefBit
  {q with flags := Flags.logic .q c.d.d.v.answer af q.flags,rip := c.d.entry+35}
def tested (t : Cpu) : Cpu := {check c t with rip := splitPC c}
def testTrace : List Obs := [(c.d.entry+28,some (c.d.base,8),none),
  (c.d.entry+32,none,none),(c.d.entry+35,none,none)]

theorem framePtr (h : Back c t es) : t.regs.rsp = c.d.base := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  exact abi.2.2.1.trans (by change c.d.d.b.low+16+8 = _;rw [baseEq,BitVec.add_assoc];rfl)

theorem testRun (h : Back c t es) : Route c t (testTrace c) (tested c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have pc : t.rip = c.d.entry+28 := abi.2.1.trans (resume c)
  have sp := framePtr c h
  have f := Private.kept (after c h)
  have first : Route c t [(c.d.entry+28,some (c.d.base,8),none)] (pair c t) := by
    refine tick (i := 8) (op := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}),4⟩)
      (by decide) pc abi.1 f rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,Ea.addr,Ea.offset,Regs.get,pc,sp]
    · simp [pair,step,Cpu.stopped,abi.1,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,sp,resultWord c h]
    · intro a w e
      cases e
      left
      simpa [atByte] using c.loans.localRead (i := 0) (n := 8) (by cases os <;> decide)
  have second : Route c (pair c t) [(c.d.entry+32,none,none)] (check c t) := by
    refine quiet (i := 9) (op := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩)
      (by decide) rfl abi.1 f rfl rfl ?_
    simp [pair,check,step,Cpu.stopped,abi.1,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,
      mask,BitVec.add_assoc]
  refine .cons first (.cons second (quiet (i := 10) (op := ⟨.jcc .e 20,2⟩)
    (by decide) rfl abi.1 f rfl rfl ?_))
  have live : (check c t).ms = none := abi.1
  have zero : Cc.eval .e (check c t).flags = (c.d.d.v.answer == 0) := by
    simp [check,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask,Cpu.undefBit]
  have canon : canonical (c.d.entry+57#64) = true := callerCanon c
    (member (r := c.d.code) (i := 57) (c.loans.text c.d.code (by simp [Data.texts])).1
      (by rw [width];decide))
  have rip : (check c t).rip = c.d.entry+35 := rfl
  by_cases e : c.d.d.v.answer = 0#64 <;>
    simp [step,Cpu.stopped,live,Op.lockIllegal,zero,e,Cpu.setRipChecked,Cpu.setRip,rip,
      BitVec.add_assoc,canon,tested,splitPC]

end Quic.OnStreamReset.X86_64
