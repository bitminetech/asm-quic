import Proofs.QuicSigalgsOkX86_64Fetch
import Std.Tactic.BVDecide

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.SigalgsOk.X86_64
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

def subtract (s : Cpu) (a b : Address) : Cpu :=
  write (cmp s .q a b) .r8 (a - b)

def shiftLength (s : Cpu) : Cpu :=
  let a := dword s.regs.rcx
  let r := dword (a <<< 8)
  let (cf, t) := s.undefBit
  let (ofl, u) := t.undefBit
  let (af, v) := u.undefBit
  write { v with flags := Flags.shiftFlags .shl .d a r 8 cf ofl af s.flags } .rcx r

def branch (base : Address) (s : Cpu) (c : Cc) (taken next : Nat) : Cpu :=
  atPC base (if c.eval s.flags then taken else next) s

def publish (s : Cpu) (i : Nat) (v : Address) : Cpu :=
  { s with mem := s.mem.writeSize .q (address s.regs.rdx i) v }

def returned (s : Cpu) : Cpu :=
  { write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp }

/-- The local integer, flag, memory and control-flow transformations. The
equations below reduce the pinned ISA step to these transformations. -/
def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .r8 (s.mem.readSize .q s.regs.rsi))
  | 1 => atPC base 5 (write (logical s .d 0) .rax 0)
  | 2 => atPC base 9 (cmp s .q s.regs.r8 4)
  | 3 => branch base s .b 84 11
  | 4 => atPC base 18 (cmp s .q s.regs.r8 65535)
  | 5 => branch base s .a 84 20
  | 6 => atPC base 27 (logical s .q (s.regs.r8 &&& 1))
  | 7 => branch base s .ne 84 29
  | 8 => atPC base 32 (write s .rcx (byteWord s 0))
  | 9 => atPC base 36 (write s .rsi (byteWord s 1))
  | 10 => atPC base 39 (shiftLength s)
  | 11 =>
    let v := dword s.regs.rcx ||| dword s.regs.rsi
    atPC base 41 (write (logical s .d (dword v)) .rcx (dword v))
  | 12 => atPC base 45 (subtract s s.regs.r8 2)
  | 13 => atPC base 48 (cmp s .q s.regs.rcx s.regs.r8)
  | 14 => branch base s .ne 84 50
  | 15 => atPC base 54 (write { s with flags := Flags.add .q s.regs.rdi 2 s.flags } .rdi (s.regs.rdi+2))
  | 16 => atPC base 57 (write s .rcx (byteWord s 0))
  | 17 => atPC base 61 (write s .rsi (byteWord s 1))
  | 18 => atPC base 64 (cmp s .d (dword s.regs.rcx) 4)
  | 19 => branch base s .ne 71 66
  | 20 => atPC base 69 (cmp s .d (dword s.regs.rsi) 3)
  | 21 => branch base s .e 79 71
  | 22 => atPC base 75 (subtract s s.regs.r8 2)
  | 23 => branch base s .ne 50 77
  | 24 => atPC base 84 s
  | 25 => atPC base 84 (write s .rax 1)
  | 26 => atPC base 87 (publish s 0 s.regs.rax)
  | 27 => atPC base 89 (write (logical s .d 0) .rax 0)
  | 28 => returned s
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

private theorem offsetValue (i : Fin encodings.length) : i.val < 29 := by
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
  change n < 29 at hn'
  have c84 := code 84 (by decide)
  have c71 := code 71 (by decide)
  have c79 := code 79 (by decide)
  have c50 : canonical (base + 50#64) = true := code 50 (by decide)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, scalar, offset, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
      Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, subtract, shiftLength, branch, publish,
      returned, pc, codeAddress, c84, c71, c79, c50, ret, qMask, BitVec.and_assoc, Scale.toVal]
  all_goals try (split <;> rfl)
  all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
  all_goals try (simp [Flags.addResult, Flags.subResult, Value.trunc, Size.mask, qMask])
  all_goals try rfl
  simp [c50]
  split <;> rfl

end Quic.SigalgsOk.X86_64
