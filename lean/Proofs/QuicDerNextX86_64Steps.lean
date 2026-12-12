import Proofs.QuicDerNextX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.DerNext.X86_64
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

def shiftLength (s : Cpu) : Cpu :=
  let a := dword s.regs.r9
  let r := dword (a <<< 8)
  let (cf, t) := s.undefBit
  let (ofl, u) := t.undefBit
  let (af, v) := u.undefBit
  write { v with flags := Flags.shiftFlags .shl .d a r 8 cf ofl af s.flags } .r9 r

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def store (s : Cpu) (i : Nat) (r : GPR) : Cpu :=
  { s with mem := s.mem.writeSize .q (address s.regs.rdx i) (reg s r) }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

/-- The local integer, flag, memory and control-flow transformations. The
equations below reduce the pinned ISA step to these transformations. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .rcx (s.mem.readSize .q s.regs.rsi))
  | 1 => atPC base 7 (cmp s .q s.regs.rcx 2)
  | 2 => branch base s .b 159 13
  | 3 => atPC base 17 (write s .r8 (byteWord s 0))
  | 4 => atPC base 20 (logical s (dword s.regs.r8))
  | 5 => branch base s .e 159 26
  | 6 => atPC base 29 (write s .rax (dword s.regs.r8))
  | 7 => atPC base 32 (write (logical s (dword s.regs.rax &&& 31)) .rax (dword s.regs.rax &&& 31))
  | 8 => atPC base 35 (cmp s .d (dword s.regs.rax) 31)
  | 9 => branch base s .e 159 37
  | 10 => atPC base 42 (write s .r9 (byteWord s 1))
  | 11 => atPC base 48 (write s .r10 2)
  | 12 => atPC base 55 (cmp s .d (dword s.regs.r9) 128)
  | 13 => branch base s .b 136 57
  | 14 => atPC base 64 (cmp s .d (dword s.regs.r9) 129)
  | 15 => branch base s .e 110 66
  | 16 => atPC base 73 (cmp s .d (dword s.regs.r9) 130)
  | 17 => branch base s .ne 159 75
  | 18 => atPC base 79 (cmp s .q s.regs.rcx 4)
  | 19 => branch base s .b 159 81
  | 20 => atPC base 86 (write s .r9 (byteWord s 2))
  | 21 => atPC base 89 (logical s (dword s.regs.r9))
  | 22 => branch base s .e 159 91
  | 23 => atPC base 95 (shiftLength s)
  | 24 => atPC base 99 (write s .rax (byteWord s 3))
  | 25 =>
    let sum := dword (dword s.regs.r9 ||| dword s.regs.rax)
    atPC base 102 (write (logical s sum) .r9 sum)
  | 26 => atPC base 108 (write s .r10 4)
  | 27 => atPC base 136 s
  | 28 => atPC base 114 (cmp s .q s.regs.rcx 3)
  | 29 => branch base s .b 159 116
  | 30 => atPC base 121 (write s .r9 (byteWord s 2))
  | 31 => atPC base 128 (cmp s .d (dword s.regs.r9) 128)
  | 32 => branch base s .b 159 130
  | 33 => atPC base 136 (write s .r10 3)
  | 34 => atPC base 140 (write s .r11 (s.regs.r10 + s.regs.r9))
  | 35 => atPC base 143 (cmp s .q s.regs.r11 s.regs.rcx)
  | 36 => branch base s .a 159 145
  | 37 => atPC base 148 (store s 0 .r8)
  | 38 => atPC base 152 (store s 8 .r10)
  | 39 => atPC base 156 (store s 16 .r11)
  | 40 => atPC base 158 (write (logical s 0) .rax 0)
  | 41 => returned s
  | 42 => atPC base 164 (write s .rax 2)
  | 43 => returned s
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

private theorem offsetValue (i : Fin encodings.length) : i.val < 44 := by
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
  change n < 44 at hn'
  have c159 := code 159 (by decide)
  have c136 := code 136 (by decide)
  have c110 := code 110 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, shiftLength, branch, store,
      returned, pc, codeAddress, c159, c136, c110, ret, qMask, BitVec.and_assoc, Scale.toVal]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
  all_goals try rfl

end Quic.DerNext.X86_64
