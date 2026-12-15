import Proofs.QuicCheckEventX86_64Bits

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

theorem enter (c : Call os) :
    ∃ s, Route c c.s (blocks c.d.a).start s ∧ At c (.test .room) s := by
  let q : Cpu := {c.s with
    regs := {c.s.regs with rsp := c.d.a.sp-8}
    flags := Flags.sub .q c.d.a.sp 8 c.s.flags
    rip := atByte c.d.a.entry 4}
  have pc : c.s.rip = atByte c.d.a.entry 0 := by simp [atByte,c.pc]
  have f : Kept c c.s := MemoryFrame.refl _ _
  have path : Route c c.s [ev c.d.a 0] q := by
    refine quiet (i := 0) (op := ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩)
      (by decide) pc c.live f rfl rfl ?_
    simp [q,X86.step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Flags.subResult,c.sp,
      c.pc,atByte]
  refine ⟨q,path,⟨f,c.live,rfl,rfl,?_,c.direction,c.event,c.room,c.output⟩,rfl,True.intro⟩
  intro z hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.CheckEvent.X86_64
