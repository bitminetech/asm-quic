import Requirements.QuicNonceX86_64
import Proofs.QuicRingFreeX86_64Equal
import Proofs.QuicNonceReference

namespace Quic.Nonce.X86_64
open X86
open Quic.RingFree.X86_64 (writeN_frame roundtrip_writeN_in roundtrip_readN_bytes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

private theorem shiftLeftDF (a b : Val) (c o af : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q a b 32 c o af f).df = f.df := rfl

private theorem shiftRightDF (a b : Val) (c o af : Bool) (f : Flags) :
    (Flags.shiftFlags .shr .q a b 32 c o af f).df = f.df := rfl

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

private theorem maskBit (i : Nat) :
    (4294967295#64).getLsbD i = decide (i < 32) := by
  change ((BitVec.allOnes 32).setWidth 64).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 32
  · simp [BitVec.getLsbD_allOnes, h, show i < 64 by omega]
  · simp [BitVec.getLsbD_allOnes, h]

private theorem lowMaskIdem (v : Val) :
    v &&& 4294967295#64 &&& 4294967295#64 = v &&& 4294967295#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, maskBit, Bool.and_assoc]

private theorem lowMaskXor (a b : Val) :
    ((a &&& 4294967295#64) ^^^ (b &&& 4294967295#64)) &&& 4294967295#64 =
      (a ^^^ b) &&& 4294967295#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases h : i < 32 <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, maskBit, h]

def low (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.rdi + 16) ^^^ (Value.bswap .q (number s).toBitVec <<< 32)
def high (s : Cpu) : Val :=
  Value.trunc .d (s.mem.readSize .d (s.regs.rdi + 24) ^^^ (Value.bswap .q (number s).toBitVec >>> 32))

def prefixMemory (n : Nat) (s : Cpu) : Mem :=
  let m := if 10 ≤ n then s.mem.writeSize .q s.regs.rdx (low s) else s.mem
  let m := if 11 ≤ n then m.writeSize .d (s.regs.rdx + 8) (high s) else m
  if 12 ≤ n then m.writeSize .d (s.regs.rdx + 12) 0 else m

theorem prefix_effects (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 14) :
    let t := executePrefix n s
    t.ms = none ∧ t.mem = prefixMemory n s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
    t.regs.rsp = s.regs.rsp ∧ (n = 13 → t.regs.rax = 0) ∧ t.rip = s.rip + BitVec.ofNat 64 offsets[n]! ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [executePrefix, instructions, offsets, prefixMemory, low, high, number, nonvolatile, ambient,
      loadLowIV, loadHighIV, loadNumber, reverseNumber, copyNumber, shiftLeft, xorLowIV, shiftRight,
      xorHighIV, storeLow, storeHigh, storePadding, clearStatus, step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
      Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get,
      Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Value.zext, Size.mask,
      Flags.logic, Flags.fromResult, Flags.shiftCount, shiftLeftDF, shiftRightDF, fullMask, lowMaskIdem, lowMaskXor, BitVec.add_assoc]

end Quic.Nonce.X86_64
