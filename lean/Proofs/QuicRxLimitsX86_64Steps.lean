import Proofs.QuicRxLimitsX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.X86_64
open X86
open Quic.Baseline (Address)

def atPC (base : Address) (n : Nat) (s : Cpu) : Cpu :=
  { s with rip := address base n }

def reg (s : Cpu) (r : GPR) : Address := s.regs.get r

def write (s : Cpu) (r : GPR) (a : Address) : Cpu := { s with regs := s.regs.set r a }

def cmp (s : Cpu) (a b : Address) : Cpu :=
  { s with flags := Flags.sub .q a b s.flags }

def logic (s : Cpu) (sz : Size) (value : Address) : Cpu :=
  { s.undefBit.2 with flags := Flags.logic sz value s.undefBit.1 s.flags }

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def load (s : Cpu) (r : GPR) (off : Nat) : Address :=
  s.mem.readSize .q (address (reg s r) off)

def store (s : Cpu) (base : GPR) (off : Nat) (r : GPR) : Cpu :=
  { s with mem := s.mem.writeSize .q (address (reg s base) off) (reg s r) }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .r8 (load s .rdx 0))
  | 1 => atPC base 13 (write s .rax 4611686018427387904)
  | 2 => atPC base 16 (cmp s s.regs.r8 s.regs.rax)
  | 3 => branch base s .ae 130 18
  | 4 => atPC base 22 (write s .r9 (load s .rdx 8))
  | 5 => atPC base 29 (write s .r10 (load s .rdi 328))
  | 6 => atPC base 32 (cmp s s.regs.r8 s.regs.r10)
  | 7 => branch base s .a 137 34
  | 8 => atPC base 41 (write s .r11 (load s .rdi 320))
  | 9 => atPC base 44 (logic s .q s.regs.r9)
  | 10 => branch base s .e 62 46
  | 11 => atPC base 50 (cmp s s.regs.r10 (-1))
  | 12 => branch base s .e 57 52
  | 13 => atPC base 55 (cmp s s.regs.r8 s.regs.r10)
  | 14 => branch base s .ne 137 57
  | 15 => atPC base 60 (cmp s s.regs.r8 s.regs.r11)
  | 16 => branch base s .b 137 62
  | 17 => atPC base 69 (cmp s s.regs.r8 (load s .rdi 336))
  | 18 => branch base s .a 130 71
  | 19 => atPC base 74 (cmp s s.regs.r8 s.regs.r11)
  | 20 => branch base s .be 114 76
  | 21 => atPC base 79 (write s .rax s.regs.r8)
  | 22 => atPC base 82 (write (cmp s s.regs.rax s.regs.r11) .rax (s.regs.rax - s.regs.r11))
  | 23 => atPC base 89 (let x := load s .rsi 2136; write {s with flags := Flags.add .q s.regs.rax x s.flags} .rax (s.regs.rax + x))
  | 24 => branch base s .b 130 91
  | 25 => atPC base 98 (cmp s s.regs.rax (load s .rsi 2128))
  | 26 => branch base s .a 130 100
  | 27 => atPC base 107 (store s .rdi 320 .r8)
  | 28 => atPC base 114 (store s .rsi 2136 .rax)
  | 29 => atPC base 116 (write (logic s .d 0) .rax 0)
  | 30 => atPC base 119 (logic s .q s.regs.r9)
  | 31 => branch base s .e 142 121
  | 32 => atPC base 128 (store s .rdi 328 .r8)
  | 33 => atPC base 142 s
  | 34 => atPC base 135 (write s .rax 3)
  | 35 => atPC base 142 s
  | 36 => atPC base 142 (write s .rax 6)
  | 37 => atPC base 145 (store s .rcx 0 .rax)
  | 38 => atPC base 147 (write (logic s .d 0) .rax 0)
  | 39 => returned s
  | _ => s

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem codeAddress (base : Address) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem scalar_step (base : Address) (s : Cpu) (i : Fin encodings.length)
    (pc : s.rip = address base (offset i)) (live : s.ms = none)
    (code : ∀ n ∈ offsets, canonical (address base n) = true)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (inst i) s = scalar base s i.val := by
  obtain ⟨n, hn⟩ := i
  change n < 40 at hn
  have c57 := code 57 (by decide)
  have c62 := code 62 (by decide)
  have c114 := code 114 (by decide)
  have c130 := code 130 (by decide)
  have c137 := code 137 (by decide)
  have c142 := code 142 (by decide)
  simp only [address] at c57 c62 c114 c130 c137 c142
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      atPC, reg, write, cmp, logic, branch, store, load, Flags.addResult, Flags.subResult,
      returned, pc, codeAddress, c57, c62, c114, c130, c137, c142, ret, qMask, BitVec.and_assoc, Scale.toVal, address, BitVec.add_assoc, BitVec.and_self]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, BitVec.and_self])
  all_goals try rfl

end Quic.RxLimits.X86_64
