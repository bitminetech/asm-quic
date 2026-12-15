import Proofs.QuicV3X86_64Room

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

open Quic.Vget (firstPayload Word)
open Quic.Vget.X86_64 (allOnes)
def incCursor (q : Cpu) : Cpu :=
  {q with
    regs := {q.regs with r10 := q.regs.r10 + 1}
    flags := {(Flags.add .q q.regs.r10 1 q.flags) with cf := q.flags.cf}, rip := q.rip + 3}

theorem incStep (q : Cpu) (live : q.ms = none) : X86.step ⟨.un .inc .q (.reg .r10),3⟩ q = incCursor q := by
  simp [incCursor, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult, Flags.inc, Flags.add, Flags.fromResult]

def maskedFirst (s : Cpu) : Cpu :=
  let value := s.regs.r9 &&& 63#64
  let (af, q) := s.undefBit
  {q with regs := {q.regs with r9 := value}, flags := Flags.logic .d value af s.flags, rip := s.rip + 4}

theorem maskStep (s : Cpu) (live : s.ms = none) : X86.step ⟨.bin .and .d (.reg .r9) (.imm 63),4⟩ s = maskedFirst s := by
  have small (w : Word) : (w &&& 63#64) &&& 0xffffffff#64 = w &&& 63#64 := by
    rw [BitVec.and_assoc]
    rfl
  have value (w : Word) : w &&& 0xffffffff#64 &&& 63#64 = w &&& 63#64 := by
    rw [BitVec.and_assoc]
    rfl
  simp [maskedFirst, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, value, small]

private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


theorem lead (h : Ready c s vs (k+1) i) (fits : i+width c i ≤ c.d.a.stop) :
    ∃ t, Route c s ((blocks c.d.a).lead i) t ∧ Copying c t vs k i 0 := by
  obtain ⟨q,path,g,pc⟩ := enough h fits
  have pos : 1 ≤ width c i := (size _ _ _).1
  have low := h.low
  have sum : num i + num (width c i) = num (i+width c i) := (BitVec.ofNat_add _ _).symm
  have mask : (inputByte c i).zeroExtend 64 &&& 63#64 = acc c i 0 := firstMask _
  have next : num i + 1 = num (i+1) := by simp [num,BitVec.ofNat_add]
  let u := {q with regs := {q.regs with r8 := num (i+width c i)}, flags := Flags.add .q q.regs.r8 q.regs.r10 q.flags,rip := q.rip+3}
  let v := maskedFirst u
  let t := incCursor v
  have one : Route c q [ev c.d.a 49] u := by
    refine quiet (i := 14) (op := ⟨.bin .add .q (.reg .r8) (.reg .r10),3⟩)
      (by decide) pc g.running g.kept rfl rfl ?_
    have eq : num (width c i) + num i = num (i+width c i) := (BitVec.add_comm _ _).trans sum
    simp [X86.step,Cpu.stopped,Op.lockIllegal,g.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,allOnes,Flags.addResult,u,g.span,g.pos,eq]
  have pu : u.rip = atByte c.d.a.entry 52 := by change q.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c u [ev c.d.a 52] v := by
    exact quiet (i := 15) (op := ⟨.bin .and .d (.reg .r9) (.imm 63),4⟩)
      (by decide) pu g.running g.kept rfl rfl (maskStep u g.running)
  have pv : v.rip = atByte c.d.a.entry 56 := by change u.rip+4 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have three : Route c v [ev c.d.a 56] t := by
    exact quiet (i := 16) (op := ⟨.un .inc .q (.reg .r10),3⟩)
      (by decide) pv g.running g.kept rfl rfl (incStep v g.running)
  have lt : Live c t vs := by
    refine ⟨g.kept,g.written,g.running,g.sp,g.amb,?_⟩
    intro r hr
    refine Eq.trans ?_ (g.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨t,((path.append one).append two).append three,
    ⟨⟨lt,h.len,by omega,by omega,g.packet,g.stop,g.output,g.left,?_⟩,?_,h.low,fits,rfl,?_⟩⟩
  · change q.regs.r10+1 = num (i+1)
    rw [g.pos,next]
  · change v.rip+3 = _;rw [pv,atByte,BitVec.add_assoc];rfl
  · change q.regs.r9 &&& 63#64 = _
    rw [g.first,mask]

end Quic.V3.X86_64
