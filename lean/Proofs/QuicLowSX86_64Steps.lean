import Proofs.QuicLowSX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)

def atPC (base : Address) (n : Nat) (s : Cpu) : Cpu :=
  { s with rip := address base n }

def reg (s : Cpu) (r : GPR) : Address := s.regs.get r

def write (s : Cpu) (r : GPR) (a : Address) : Cpu := { s with regs := s.regs.set r a }

def setFlags (s : Cpu) (flags : Flags) : Cpu := { s with flags }

def cmp (s : Cpu) (a b : Address) : Cpu :=
  { s with flags := Flags.sub .q a b s.flags }

def logical (s : Cpu) (size : Size) (a : Address) : Cpu :=
  { s.undefBit.2 with flags := Flags.logic size a s.undefBit.1 s.flags }

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def store (s : Cpu) (i : Nat) (r : GPR) : Cpu :=
  { s with mem := s.mem.writeSize .q (address s.regs.rdi i) (reg s r) }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

/-- Value, memory and control updates extracted from the fetched instructions. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .rax (s.mem.readSize .q (address s.regs.rdi 0)))
  | 1 => atPC base 7 (write s .rcx (s.mem.readSize .q (address s.regs.rdi 8)))
  | 2 => atPC base 11 (write s .rdx (s.mem.readSize .q (address s.regs.rdi 16)))
  | 3 => atPC base 15 (write s .rsi (s.mem.readSize .q (address s.regs.rdi 24)))
  | 4 => atPC base 18 (write s .rax (Value.bswap .q (reg s .rax)))
  | 5 => atPC base 21 (write s .rcx (Value.bswap .q (reg s .rcx)))
  | 6 => atPC base 24 (write s .rdx (Value.bswap .q (reg s .rdx)))
  | 7 => atPC base 27 (write s .rsi (Value.bswap .q (reg s .rsi)))
  | 8 => atPC base 30 (write s .r8 (reg s .rax))
  | 9 => let result := (reg s .r8) ||| (reg s .rcx)
      atPC base 33 (write (logical s .q result) .r8 result)
  | 10 => let result := (reg s .r8) ||| (reg s .rdx)
      atPC base 36 (write (logical s .q result) .r8 result)
  | 11 => let result := (reg s .r8) ||| (reg s .rsi)
      atPC base 39 (write (logical s .q result) .r8 result)
  | 12 => branch base s .e 192 45
  | 13 => atPC base 55 (write s .r8 0x7fffffffffffffff)
  | 14 => atPC base 58 (cmp s (reg s .rax) (reg s .r8))
  | 15 => branch base s .a 100 60
  | 16 => branch base s .b 189 62
  | 17 => atPC base 66 (cmp s (reg s .rcx) 0xffffffffffffffff)
  | 18 => branch base s .b 189 68
  | 19 => atPC base 78 (write s .r8 0x5d576e7357a4501d)
  | 20 => atPC base 81 (cmp s (reg s .rdx) (reg s .r8))
  | 21 => branch base s .a 100 83
  | 22 => branch base s .b 189 85
  | 23 => atPC base 95 (write s .r8 0xdfe92f46681b20a0)
  | 24 => atPC base 98 (cmp s (reg s .rsi) (reg s .r8))
  | 25 => branch base s .be 189 100
  | 26 => atPC base 110 (write s .r8 0xbfd25e8cd0364141)
  | 27 => atPC base 120 (write s .r9 0xbaaedce6af48a03b)
  | 28 => atPC base 127 (write s .r10 0xfffffffffffffffe)
  | 29 => atPC base 134 (write s .r11 0xffffffffffffffff)
  | 30 => atPC base 137 (write (cmp s (reg s .r8) (reg s .rsi)) .r8 (Flags.subResult .q (reg s .r8) (reg s .rsi)))
  | 31 => let a := reg s .r9
      let b := reg s .rdx
      let cin := s.flags.cf
      atPC base 140 (write (setFlags s (Flags.sbb .q a b cin s.flags)) .r9 (Flags.sbbResult .q a b cin))
  | 32 => let a := reg s .r10
      let b := reg s .rcx
      let cin := s.flags.cf
      atPC base 143 (write (setFlags s (Flags.sbb .q a b cin s.flags)) .r10 (Flags.sbbResult .q a b cin))
  | 33 => let a := reg s .r11
      let b := reg s .rax
      let cin := s.flags.cf
      atPC base 146 (write (setFlags s (Flags.sbb .q a b cin s.flags)) .r11 (Flags.sbbResult .q a b cin))
  | 34 => branch base s .b 192 148
  | 35 => atPC base 151 (write s .rax (reg s .r11))
  | 36 => let result := (reg s .rax) ||| (reg s .r10)
      atPC base 154 (write (logical s .q result) .rax result)
  | 37 => let result := (reg s .rax) ||| (reg s .r9)
      atPC base 157 (write (logical s .q result) .rax result)
  | 38 => let result := (reg s .rax) ||| (reg s .r8)
      atPC base 160 (write (logical s .q result) .rax result)
  | 39 => branch base s .e 192 162
  | 40 => atPC base 165 (write s .r11 (Value.bswap .q (reg s .r11)))
  | 41 => atPC base 168 (write s .r10 (Value.bswap .q (reg s .r10)))
  | 42 => atPC base 171 (write s .r9 (Value.bswap .q (reg s .r9)))
  | 43 => atPC base 174 (write s .r8 (Value.bswap .q (reg s .r8)))
  | 44 => atPC base 177 (store s 0 .r11)
  | 45 => atPC base 181 (store s 8 .r10)
  | 46 => atPC base 185 (store s 16 .r9)
  | 47 => atPC base 189 (store s 24 .r8)
  | 48 => atPC base 191 (write (logical s .d 0) .rax 0)
  | 49 => returned s
  | 50 => atPC base 197 (write s .rax 0x2)
  | 51 => returned s
  | _ => s

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem offsetValue (i : Fin encodings.length) : i.val < 52 := by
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
  change n < 52 at hn'
  have c100 := code 100 (by decide)
  have c189 := code 189 (by decide)
  have c192 := code 192 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      atPC, reg, write, cmp, setFlags, logical, branch, store, returned, pc, codeAddress, ret, qMask,
      BitVec.and_assoc, Scale.toVal, c100, c189, c192]
  all_goals try (split <;> rfl)
  all_goals try rfl
  all_goals simp [address]

end Quic.LowS.X86_64
