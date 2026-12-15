import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86RingEnd

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.Rd8.X86_64 (allOnes)

def ringShift (s : Cpu) : Cpu :=
  let w := s.regs.rax
  let x := w >>> (24 : Nat)
  let (cf,s) := s.undefBit
  let (ofl,s) := s.undefBit
  let (af,s) := s.undefBit
  {s with regs := {s.regs with rax := x}, flags := Flags.shiftFlags .shr .q w x 24 cf ofl af s.flags, rip := s.rip+4}

def ringMask (s : Cpu) : Cpu :=
  let (af,s) := s.undefBit
  let v := s.regs.rax &&& 3
  {s with regs := {s.regs with rax := v}, flags := Flags.logic .d v af s.flags, rip := s.rip+3}

theorem shiftFlags (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 24),4⟩ s = ringShift s := by
  simp [ringShift,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Flags.shiftCount,
    Value.trunc,Size.mask,Value.writeView,allOnes,Regs.get,Regs.set]

theorem maskFlags (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .and .d (.reg .rax) (.imm 3),3⟩ s = ringMask s := by
  simp [ringMask,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,
    Value.trunc,Value.writeView,Size.mask,BitVec.and_assoc,Regs.get,Regs.set]

theorem cmpBits (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .d (.reg .rax) (.imm 3),3⟩ s =
      {s with flags := Flags.sub .d (s.regs.rax &&& 4294967295#64) 3 s.flags, rip := s.rip+3} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,Regs.get]

theorem cmpBitsFlag (v : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .d (bothBits v &&& 4294967295#64) 3 f) = true ↔ bothBits v ≠ 3 := by
  have h : (bothBits v).toNat < 4 := by
    unfold bothBits
    rw [BitVec.toNat_and]
    change _ &&& 3 < 4
    rw [show (3 : Nat) = 2^2-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have eq : bothBits v = 0 ∨ bothBits v = 1 ∨ bothBits v = 2 ∨ bothBits v = 3 := by
    rw [BitVec.toNat_eq,BitVec.toNat_eq,BitVec.toNat_eq,BitVec.toNat_eq]
    change _ = 0 ∨ _ = 1 ∨ _ = 2 ∨ _ = 3
    omega
  rcases eq with h|h|h|h <;> rw [h] <;>
    simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask]

end Quic.HistoryReserve.X86_64
