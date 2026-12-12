import Proofs.QuicDerIntPutX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.X86_64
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

/-- Integer and memory effects reached by the linked instruction bytes. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 5 (write s .rcx 32)
  | 1 => atPC base 8 (write s .rax (byteWord s 0))
  | 2 => atPC base 11 (cmp s .d (dword s.regs.rcx) 1)
  | 3 => branch base s .e 26 13
  | 4 => atPC base 15 (logical s (dword s.regs.rax))
  | 5 => branch base s .ne 26 17
  | 6 => atPC base 21 (arithmetic s .add .q .rdi 1)
  | 7 => atPC base 24 (arithmetic s .sub .d .rcx 1)
  | 8 => atPC base 5 s
  | 9 => atPC base 32 (write s .r8 2)
  | 10 => atPC base 35 (store s .b s.regs.rsi s.regs.r8)
  | 11 => atPC base 38 (write s .r8 (dword s.regs.rcx))
  | 12 => atPC base 41 (write s .r9 s.regs.rsi)
  | 13 => atPC base 45 (arithmetic s .add .q .rsi 2)
  | 14 => atPC base 50 (cmp s .d (dword s.regs.rax) 128)
  | 15 => branch base s .b 63 52
  | 16 => atPC base 55 (store s .b s.regs.rsi 0)
  | 17 => atPC base 59 (arithmetic s .add .q .rsi 1)
  | 18 => atPC base 63 (arithmetic s .add .d .r8 1)
  | 19 => atPC base 67 (store s .b (s.regs.r9 + 1) s.regs.r8)
  | 20 => atPC base 71 (arithmetic s .add .q .r8 2)
  | 21 => atPC base 74 (store s .q s.regs.rdx s.regs.r8)
  | 22 => atPC base 77 (write s .rax (byteWord s 0))
  | 23 => atPC base 79 (store s .b s.regs.rsi s.regs.rax)
  | 24 => atPC base 83 (arithmetic s .add .q .rdi 1)
  | 25 => atPC base 87 (arithmetic s .add .q .rsi 1)
  | 26 => atPC base 90 (arithmetic s .sub .d .rcx 1)
  | 27 => branch base s .ne 74 92
  | 28 => atPC base 94 (write (logical s 0) .rax 0)
  | 29 => returned s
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

private theorem offsetValue (i : Fin encodings.length) : i.val < 30 := by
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
  change n < 30 at hn'
  have c5 := code 5 (by decide)
  have c26 := code 26 (by decide)
  have c63 := code 63 (by decide)
  have c74 := code 74 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  change canonical (base + 5#64) = true at c5
  change canonical (base + 26#64) = true at c26
  change canonical (base + 63#64) = true at c63
  change canonical (base + 74#64) = true at c74

  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, arithmetic, branch, store,
      returned, pc, codeAddress, c5, c26, c63, c74, ret, qMask, BitVec.and_assoc, Scale.toVal]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
  all_goals try (simp [Flags.addResult, Flags.subResult, Value.trunc, Size.mask, qMask, BitVec.and_assoc])
  all_goals try (rw [BitVec.and_assoc]; rfl)
  all_goals try (split <;> simp_all)
  all_goals try rfl
  all_goals intro bad
  all_goals first | exact Bool.noConfusion (c5.symm.trans bad) | exact Bool.noConfusion (c74.symm.trans bad)


end Quic.DerIntPut.X86_64
