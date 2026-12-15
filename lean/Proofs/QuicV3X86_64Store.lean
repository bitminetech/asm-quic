import Proofs.QuicV3X86_64Put

namespace Quic.V3.X86_64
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
variable {vs : List Address} {i k j : Nat}

open Quic.Vget.X86_64 (allOnes)

theorem store (h : Copying c s vs k i (width c i - 1)) :
    ∃ t, Route c s ((blocks c.d.a).store (2-k)) t ∧
      Ready c t (vs ++ [field (model os) c i]) k (i+width c i) := by
  obtain ⟨q,path,g,pcopy,pc⟩ := complete h
  have len := g.len
  have small : k ≤ 2 := by omega
  have count : vs.length = 2-k := by omega
  let v := field (model os) c i
  let u := stored c q vs.length v
  obtain ⟨one,gu,pu⟩ := putField g.toLive (by omega) pc g.output pcopy
  change u.rip = atByte c.d.a.entry 84 at pu
  have len' : (vs ++ [v]).length + k = 3 := by simp;omega
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  let y := {u with regs := {u.regs with rdx := c.d.a.slot (vs.length+1)}, flags := Flags.add .q u.regs.rdx 8 u.flags,rip := u.rip+4}
  let z := {y with regs := {y.regs with r11 := num k}, flags := Flags.dec .q y.regs.r11 y.flags,rip := y.rip+3}
  let t := {z with rip := atByte c.d.a.entry (if k = 0 then 93 else 13)}
  have live : u.ms = none := gu.running
  have two : Route c u [ev c.d.a 84] y := by
    refine quiet (i := 25) (op := ⟨.bin .add .q (.reg .rdx) (.imm 8),4⟩)
      (by decide) pu gu.running gu.kept rfl rfl ?_
    have base : u.regs.rdx = c.d.a.slot vs.length := g.output
    simp [X86.step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,allOnes,Flags.addResult,y,base,slotNext]
    erw [slotNext]
  have py : y.rip = atByte c.d.a.entry 88 := by change u.rip+4 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have three : Route c y [ev c.d.a 88] z := by
    refine quiet (i := 26) (op := ⟨.un .dec .q (.reg .r11),3⟩)
      (by decide) py gu.running gu.kept rfl rfl ?_
    have left : y.regs.r11 = num (k+1) := g.left
    have sub : num (k+1) - 1#64 = num k := by rcases casesK with rfl|rfl|rfl <;> decide
    have running : y.ms = none := live
    simp [X86.step,Cpu.stopped,Op.lockIllegal,running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,allOnes,Flags.subResult,z,left,sub]
  have pz : z.rip = atByte c.d.a.entry 91 := by change y.rip+3 = _;rw [py,atByte,BitVec.add_assoc];rfl
  have four : Route c z [ev c.d.a 91] t := by
    refine quiet (i := 27) (op := ⟨.jcc .ne (-80),2⟩) (by decide) pz gu.running gu.kept rfl rfl ?_
    have flag : Cc.eval .ne z.flags = decide (k ≠ 0) := by
      change Cc.eval .ne (Flags.dec .q q.regs.r11 y.flags) = _
      rw [g.left]
      rcases casesK with rfl|rfl|rfl <;> rfl
    have running : z.ms = none := live
    have dest : z.rip+2#64+18446744073709551536#64 = atByte c.d.a.entry 13 := by
      rw [pz];simp [atByte,BitVec.add_assoc]
    have canon := canonicalCode c (i := 13) (by decide)
    by_cases ok : k = 0
    · simp [X86.step,Cpu.stopped,Op.lockIllegal,running,t,flag,ok,Cpu.setRip,pz,atByte,BitVec.add_assoc]
    · simp [X86.step,Cpu.stopped,Op.lockIllegal,running,t,flag,ok,Cpu.setRip,Cpu.setRipChecked,dest,canon]
  have l : Live c t (vs ++ [v]) := by
    refine ⟨gu.kept,gu.written,gu.running,gu.sp,gu.amb,?_⟩
    intro r hr
    refine Eq.trans ?_ (gu.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [← count]
  exact ⟨t,(((path.append one).append two).append three).append four,
    ⟨⟨l,len',g.low,g.high,g.packet,g.stop,by rw [List.length_append,List.length_singleton],rfl,g.pos⟩,rfl⟩⟩

end Quic.V3.X86_64
