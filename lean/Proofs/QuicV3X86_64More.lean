import Proofs.QuicV3X86_64Inner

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
private def orPayload (q : Cpu) : Cpu :=
  let value := q.regs.r9 ||| q.regs.rcx
  let (af, q') := q.undefBit
  {q' with regs := {q'.regs with r9 := value}, flags := Flags.logic .q value af q.flags, rip := q.rip + 3}

private theorem orStep (q : Cpu) (live : q.ms = none) :
    X86.step ⟨.bin .or .q (.reg .r9) (.reg .rcx),3⟩ q = orPayload q := by
  simp [orPayload, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]


theorem more (h : Copying c s vs k i j) (lt : j+1 < width c i) :
    ∃ t, Route c s ((blocks c.d.a).more (i+(j+1))) t ∧ Copying c t vs k i (j+1) := by
  obtain ⟨q,path,g,pc⟩ := again h lt
  have fits := h.fits
  have low := h.beginAt
  have bound : i+(j+1) < c.d.a.stop := by omega
  let b := inputByte c (i+(j+1))
  let u := shifted q .shl .q .r9 8 4
  let v := readRCX u b
  let w := orPayload v
  let z := incCursor w
  let t := {z with rip := atByte c.d.a.entry 59}
  have one : Route c q [ev c.d.a 64] u := by
    exact quiet (i := 19) (op := ⟨.shift .shl .q (.reg .r9) (.imm8 8),4⟩)
      (by decide) pc g.running g.kept rfl rfl (shiftStep q g.running .shl .q .r9 (.imm8 8) 4)
  have pu : u.rip = atByte c.d.a.entry 68 := by change q.rip+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have ur : u.regs = {q.regs with r9 := acc c i j <<< (8 : Nat)} := by
    rw [readShifted]
    simp [Value.writeView,Value.trunc,Size.mask,allOnes,Regs.get,Regs.set,g.payload]
  have lu : Live c u vs := by
    refine ⟨g.kept,g.written,g.running,g.sp,g.amb,?_⟩
    intro r hr
    refine Eq.trans ?_ (g.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have gu : Loop c u vs (k+1) (i+(j+1)) :=
    ⟨lu,g.len,g.low,g.high,g.packet,g.stop,g.output,g.left,g.pos⟩
  obtain ⟨two,gv,pv⟩ := tailByte gu pu bound
  have three : Route c v [ev c.d.a 73] w := by
    exact quiet (i := 21) (op := ⟨.bin .or .q (.reg .r9) (.reg .rcx),3⟩)
      (by decide) pv gv.running gv.kept rfl rfl (orStep v gv.running)
  have pw : w.rip = atByte c.d.a.entry 76 := by
    change v.rip+3 = _
    change v.rip = _ at pv
    rw [pv,atByte,BitVec.add_assoc];rfl
  have four : Route c w [ev c.d.a 76] z := by
    exact quiet (i := 22) (op := ⟨.un .inc .q (.reg .r10),3⟩)
      (by decide) pw gv.running gv.kept rfl rfl (incStep w gv.running)
  have pz : z.rip = atByte c.d.a.entry 79 := by change w.rip+3 = _;rw [pw,atByte,BitVec.add_assoc];rfl
  have five : Route c z [ev c.d.a 79] t := by
    refine quiet (i := 23) (op := ⟨.jmp (.rel (-22)),2⟩)
      (by decide) pz gv.running gv.kept rfl rfl ?_
    have live : z.ms = none := gv.running
    have dest : z.rip+2#64+18446744073709551594#64 = atByte c.d.a.entry 59 := by
      rw [pz];simp [atByte,BitVec.add_assoc]
    have canon := canonicalCode c (i := 59) (by decide)
    simp [X86.step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon,t]
  have l : Live c t vs := by
    refine ⟨g.kept,g.written,g.running,g.sp,g.amb,?_⟩
    intro r hr
    refine Eq.trans ?_ (g.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨t,((((path.append one).append two).append three).append four).append five,
    ⟨⟨l,h.len,by omega,by omega,g.packet,g.stop,g.output,g.left,?_⟩,rfl,low,fits,g.endAt,?_⟩⟩
  · change q.regs.r10 + 1 = _
    rw [g.pos,nextPos]
  · change u.regs.r9 ||| (inputByte c (i+(j+1))).zeroExtend 64 = _
    rw [ur]
    exact nextAcc c i j

end Quic.V3.X86_64
