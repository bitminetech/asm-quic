import Proofs.QuicDerIntGetX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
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

def logical (s : Cpu) (sz : Size) (a : Address) : Cpu :=
  { s.undefBit.2 with flags := Flags.logic sz a s.undefBit.1 s.flags }

def arithmetic (s : Cpu) (op : BinKind) (sz : Size) (r : GPR) (b : Address) : Cpu :=
  let a := if sz = .d then dword (reg s r) else reg s r
  match op with
  | .add => write {s with flags := Flags.add sz a b s.flags} r
      (if sz = .d then dword (a + b) else a + b)
  | _ => write (cmp s sz a b) r (if sz = .d then dword (a - b) else a - b)

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def store (s : Cpu) (sz : Size) (a : Address) (v : Address) : Cpu :=
  { s with mem := s.mem.writeSize sz a (v &&& sz.mask) }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

def unary (s : Cpu) (inc : Bool) (r : GPR) : Cpu :=
  let a := reg s r
  if inc then write {s with flags := Flags.inc .q a s.flags} r (a+1)
  else write {s with flags := Flags.dec .q a s.flags} r (a-1)

/-- Register, status, and memory effects of the fetched instructions. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 5 (cmp s .q (s.mem.readSize .q (s.regs.rsi + 16)) 8)
  | 1 => branch base s .b 209 11
  | 2 => atPC base 16 (cmp s .q (s.mem.readSize .q (s.regs.rsi + 24)) 32)
  | 3 => branch base s .b 209 22
  | 4 => atPC base 26 (write s .r8 (s.mem.readSize .q (s.regs.rsi + 8)))
  | 5 => atPC base 29 (write s .r9 (s.mem.readSize .q s.regs.rsi))
  | 6 => atPC base 32 (cmp s .q s.regs.r8 s.regs.r9)
  | 7 => branch base s .a 199 38
  | 8 => atPC base 41 (arithmetic s .sub .q .r9 s.regs.r8)
  | 9 => atPC base 45 (cmp s .q s.regs.r9 3)
  | 10 => branch base s .b 199 51
  | 11 => atPC base 54 (arithmetic s .add .q .rdi s.regs.r8)
  | 12 => atPC base 57 (cmp s .b (byteWord s 0) 2)
  | 13 => branch base s .ne 199 63
  | 14 => atPC base 68 (write s .r10 (byteWord s 1))
  | 15 => atPC base 71 (logical s .q s.regs.r10)
  | 16 => branch base s .e 199 73
  | 17 => atPC base 77 (cmp s .q s.regs.r10 33)
  | 18 => branch base s .a 199 79
  | 19 => atPC base 83 (arithmetic s .sub .q .r9 2)
  | 20 => atPC base 86 (cmp s .q s.regs.r10 s.regs.r9)
  | 21 => branch base s .a 199 88
  | 22 => atPC base 92 (arithmetic s .add .q .rdi 2)
  | 23 => atPC base 96 (write s .r11 (byteWord s 0))
  | 24 => atPC base 103 (cmp s .q s.regs.r11 128)
  | 25 => branch base s .ae 199 105
  | 26 => atPC base 108 (logical s .q s.regs.r11)
  | 27 => branch base s .ne 132 110
  | 28 => atPC base 114 (cmp s .q s.regs.r10 1)
  | 29 => branch base s .e 199 116
  | 30 => atPC base 121 (write s .r11 (byteWord s 1))
  | 31 => atPC base 128 (cmp s .q s.regs.r11 128)
  | 32 => branch base s .b 199 130
  | 33 => atPC base 138 s
  | 34 => atPC base 136 (cmp s .q s.regs.r10 32)
  | 35 => branch base s .a 199 138
  | 36 => atPC base 143 (write s .rax (s.regs.r8 + s.regs.r10 + 2))
  | 37 => atPC base 146 (store s .q s.regs.rdx s.regs.rax)
  | 38 => atPC base 150 (cmp s .q s.regs.r10 33)
  | 39 => branch base s .ne 158 152
  | 40 => atPC base 155 (unary s true .rdi)
  | 41 => atPC base 158 (unary s false .r10)
  | 42 => atPC base 164 (write s .r9 32)
  | 43 => atPC base 167 (arithmetic s .sub .q .r9 s.regs.r10)
  | 44 => branch base s .e 180 169
  | 45 => atPC base 172 (store s .b s.regs.rcx 0)
  | 46 => atPC base 175 (unary s true .rcx)
  | 47 => atPC base 178 (unary s false .r9)
  | 48 => branch base s .ne 169 180
  | 49 => atPC base 183 (write s .rax (byteWord s 0))
  | 50 => atPC base 185 (store s .b s.regs.rcx s.regs.rax)
  | 51 => atPC base 188 (unary s true .rdi)
  | 52 => atPC base 191 (unary s true .rcx)
  | 53 => atPC base 194 (unary s false .r10)
  | 54 => branch base s .ne 180 196
  | 55 => atPC base 198 (write (logical s .d 0) .rax 0)
  | 56 => returned s
  | 57 => atPC base 206 (store s .q s.regs.rdx 0)
  | 58 => atPC base 208 (write (logical s .d 0) .rax 0)
  | 59 => returned s
  | 60 => atPC base 214 (write s .rax 1)
  | 61 => returned s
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

private theorem offsetValue (i : Fin encodings.length) : i.val < 62 := by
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
  change n < 62 at hn'
  have c132 := code 132 (by decide)
  have c138 := code 138 (by decide)
  have c158 := code 158 (by decide)
  have c169 := code 169 (by decide)
  have c180 := code 180 (by decide)
  have c199 := code 199 (by decide)
  have c209 := code 209 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  change canonical (base + 132#64) = true at c132
  change canonical (base + 138#64) = true at c138
  change canonical (base + 158#64) = true at c158
  change canonical (base + 169#64) = true at c169
  change canonical (base + 180#64) = true at c180
  change canonical (base + 199#64) = true at c199
  change canonical (base + 209#64) = true at c209

  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, arithmetic, branch, store,
      returned, pc, codeAddress, c132, c138, c158, c169, c180, c199, c209, ret, qMask, BitVec.and_assoc, Scale.toVal, unary, Flags.addResult, Flags.subResult,
      BitVec.and_self]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
  all_goals try (simp [Flags.addResult, Flags.subResult, Value.trunc, Size.mask, qMask, BitVec.and_assoc])
  all_goals try (rw [BitVec.and_assoc]; rfl)
  all_goals try (split <;> simp_all)
  all_goals try rfl
  all_goals try intro bad
  all_goals first | exact Bool.noConfusion (c132.symm.trans bad) | exact Bool.noConfusion (c138.symm.trans bad) | exact Bool.noConfusion (c158.symm.trans bad) | exact Bool.noConfusion (c169.symm.trans bad) | exact Bool.noConfusion (c180.symm.trans bad) | exact Bool.noConfusion (c199.symm.trans bad) | exact Bool.noConfusion (c209.symm.trans bad)


end Quic.DerIntGet.X86_64
