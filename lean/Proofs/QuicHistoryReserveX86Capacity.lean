import Proofs.QuicRd8X86_64
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Header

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

def one : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
def power : Instr := ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
def subtract : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 16), 4⟩

def shifted (s : Cpu) (n : Nat) : Cpu :=
  let d1 := s.undefBit.2
  let d2 := d1.undefBit.2
  let d3 := d2.undefBit.2
  let block := (1 : Val) <<< n
  {d3 with
    regs := {s.regs with rax := block}
    rip := s.rip + 3
    flags := Flags.shiftFlags .shl .q 1 block n s.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags}

theorem one_effect (s : Cpu) (live : s.ms = none) :
    step one s = {s with regs := {s.regs with rax := 1}, rip := s.rip + 5} := by
  simp [one, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView, Regs.set]

theorem shift_effect (s : Cpu) (n : Nat) (valid : 6 ≤ n ∧ n ≤ 40)
    (atCount : s.regs.rcx = BitVec.ofNat 64 n) (oneValue : s.regs.rax = 1)
    (live : s.ms = none) : step power s = shifted s n := by
  have amount : Flags.shiftCount .q (s.regs.rcx.setWidth 8 &&& 255#8) = n := by
    simp [Flags.shiftCount, Regs.get, atCount, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp [power, shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, allOnes, amount, Regs.get, Regs.set, Cpu.setFlags, Cpu.undefBit, oneValue, show n ≠ 0 by omega]

theorem subtract_effect (s : Cpu) (live : s.ms = none) :
    step subtract s = {s with
      regs := {s.regs with rax := s.regs.rax - 16}
      flags := Flags.sub .q s.regs.rax 16 s.flags
      rip := s.rip + 4} := by
  simp [subtract, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.subResult]

def cleared (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  { s with regs := {s.regs with rdx := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2 }

theorem clearRdx (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ s = cleared s := by
  simp [cleared,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask]

def remainder (n : Nat) := BitVec.ofNat 64 ((2^n - 16) % 24)

theorem capacityFormula {n : Nat} (range : 6 ≤ n ∧ n ≤ 40) :
    Value.divPairU .q 0 (((1 : Val) <<< n) - 16) 24 =
      some (BitVec.ofNat 64 (payloadCapacity n),remainder n) := by
  have all : ∀ i : Fin 35, Value.divPairU .q 0 (((1 : Val) <<< (i.val+6)) - 16) 24 =
      some (BitVec.ofNat 64 (payloadCapacity (i.val+6)),remainder (i.val+6)) := by decide +kernel
  have h := all ⟨n-6,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel range.1] at h
  exact h

def divided (s : Cpu) (n : Nat) : Cpu :=
  let (cf,s) := s.undefBit
  let (pf,s) := s.undefBit
  let (af,s) := s.undefBit
  let (zf,s) := s.undefBit
  let (sf,s) := s.undefBit
  let (ofl,s) := s.undefBit
  {s with
    regs := {s.regs with rax := BitVec.ofNat 64 (payloadCapacity n),rdx := remainder n}
    flags := Flags.divFlags cf pf af zf sf ofl s.flags
    rip := s.rip+3}

theorem divCapacity {n : Nat} (s : Cpu) (range : 6 ≤ n ∧ n ≤ 40) (live : s.ms = none)
    (num : s.regs.rax = ((1 : Val) <<< n) - 16) (hi : s.regs.rdx = 0)
    (den : s.regs.rcx = 24) :
    step ⟨.muldiv .div .q (.reg .rcx),3⟩ s = divided s n := by
  have eq := capacityFormula range
  rw [← num,← hi,← den] at eq
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.mdHi,Cpu.readOperand,Cpu.getReg,
    Value.trunc,Size.mask,allOnes,Regs.get,eq,divided,Cpu.setMdPair,Cpu.setRip,Cpu.setReg,
    Cpu.setFlags,Cpu.undefBit,Value.writeView,Regs.set]


end Quic.HistoryReserve.X86_64
