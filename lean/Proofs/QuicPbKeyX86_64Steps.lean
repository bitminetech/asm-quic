import Proofs.QuicPbKeyX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.PbKey.X86_64
open X86
open Quic.Baseline (Address)

def atPC (base : Address) (n : Nat) (s : Cpu) : Cpu :=
  { s with rip := address base n }

def reg (s : Cpu) (r : GPR) : Address := s.regs.get r

def write (s : Cpu) (r : GPR) (a : Address) : Cpu := { s with regs := s.regs.set r a }

def dword (a : Address) : Address := a &&& 4294967295#64

def byteWord (s : Cpu) (i : Nat) : Address :=
  (s.mem.read (address s.regs.rdi i)).setWidth 64

def cmp (s : Cpu) (sz : Size) (a b : Address) : Cpu :=
  { s with flags := Flags.sub sz a b s.flags }

def logical (s : Cpu) (a : Address) : Cpu :=
  { s.undefBit.2 with flags := Flags.logic .d a s.undefBit.1 s.flags }

def subtract (s : Cpu) (a b : Address) : Cpu :=
  write (cmp s .q a b) .rsi (a - b)

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def store (s : Cpu) (i : Nat) (v : Address) : Cpu :=
  { s with mem := s.mem.writeSize .q (address s.regs.rdx i) v }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

/-- The local integer, flag, memory and control-flow transformations. The
equations below reduce the pinned ISA step to these transformations. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .rsi (s.mem.readSize .q s.regs.rsi))
  | 1 => atPC base 7 (cmp s .q s.regs.rsi 4)
  | 2 => branch base s .b 79 9
  | 3 => atPC base 12 (write s .rax (byteWord s 0))
  | 4 => atPC base 15 (cmp s .d (dword s.regs.rax) 8)
  | 5 => branch base s .ne 79 17
  | 6 => atPC base 21 (write s .rcx (byteWord s 1))
  | 7 => atPC base 27 (cmp s .d (dword s.regs.rcx) 128)
  | 8 => branch base s .ae 79 29
  | 9 => atPC base 33 (write s .rax (byteWord s 2))
  | 10 => atPC base 36 (cmp s .d (dword s.regs.rax) 18)
  | 11 => branch base s .ne 79 38
  | 12 => atPC base 43 (write s .r8 (byteWord s 3))
  | 13 => atPC base 50 (cmp s .d (dword s.regs.r8) 128)
  | 14 => branch base s .ae 79 52
  | 15 => atPC base 56 (subtract s s.regs.rsi 4)
  | 16 => atPC base 59 (cmp s .q s.regs.rsi s.regs.r8)
  | 17 => branch base s .ne 79 61
  | 18 => atPC base 64 (store s 0 s.regs.rcx)
  | 19 => atPC base 72 (store s 8 4)
  | 20 => atPC base 76 (store s 16 s.regs.r8)
  | 21 => atPC base 78 (write (logical s 0) .rax 0)
  | 22 => returned s
  | 23 => atPC base 84 (write s .rax 2)
  | 24 => returned s
  | _ => s

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem byteMask (b : BitVec 8) :
    b.setWidth 64 &&& 255#64 = b.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 8)]
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

private theorem offsetValue (i : Fin encodings.length) : i.val < 25 := by
  exact i.isLt

private theorem codeAddress (base : Address) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem scalar_step (base : Address) (s : Cpu) (i : Fin encodings.length)
    (pc : s.rip = address base (offset i)) (live : s.ms = none)
    (code : ∀ n ∈ offsets, canonical (address base n) = true)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (inst i) s = scalar base s i.val := by
  obtain ⟨n, hn⟩ := i
  have hn' := offsetValue ⟨n, hn⟩
  change n < 25 at hn'
  have c79 := code 79 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, subtract, branch, store,
      returned, pc, codeAddress, c79, ret, qMask, BitVec.and_assoc, Scale.toVal]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
  all_goals try (simp [Flags.subResult, Value.trunc, Size.mask, qMask])
  all_goals try rfl

end Quic.PbKey.X86_64
