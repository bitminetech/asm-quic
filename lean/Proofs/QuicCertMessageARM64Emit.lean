import Proofs.QuicCertMessageARM64Walk

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

private theorem writePermSame (m : Memory) (p : Word) (b : Byte)
    (q : Word) (n : Nat) : (m.write8 p b).canWrite q n = m.canWrite q n :=
  writePermUnchanged (funext (permUnchanged m p b)) q n

def headerRows (b d : Word) : List Row :=
  [bare b 15,
   bare b 16,
   writing b 17 (atOffset d 0) 1,
   writing b 18 (atOffset d 1) 1,
   bare b 19,
   writing b 20 (atOffset d 3) 1,
   bare b 21,
   writing b 22 (atOffset d 2) 1,
   writing b 23 (atOffset d 4) 1,
   writing b 24 (atOffset d 5) 1,
   bare b 25,
   writing b 26 (atOffset d 7) 1,
   bare b 27,
   writing b 28 (atOffset d 6) 1,
   writing b 29 (atOffset d 8) 1,
   writing b 30 (atOffset d 10) 1,
   bare b 31,
   writing b 32 (atOffset d 9) 1,
   bare b 33]

def low (n : Word) : Byte := n.setWidth 8
def high (n : Word) : Byte := low (n >>> 8)

def headerMemory (m : Memory) (d n : Word) : Memory :=
  let put := fun (m : Memory) i v => m.write8 (atOffset d i) v
  put (put (put (put (put (put (put (put (put (put (put m
    0 11) 1 0) 3 (low (n + 9))) 2 (high (n + 9))) 4 0) 5 0)
    7 (low (n + 5))) 6 (high (n + 5))) 8 0) 10 (low n)) 9 (high n)

structure HeaderResult (b d : Word) (s t : CPU) : Prop where
  worked : plan b (headerRows b d) s t
  pc : t.pc = site b 34
  destination : reg t 2 = atOffset d 11
  source : reg t 0 = reg s 0
  output : reg t 3 = reg s 3
  count : reg t 4 = reg s 4
  total : reg t 7 = reg s 7
  memory : t.mem = headerMemory s.mem d (reg s 4)

theorem emitHeader (pc : s.pc = site b 15) (dest : reg s 2 + reg s 5 = d)
    (permit : ∀ i < 11, s.mem.canWrite (atOffset d i) 1 = true) :
    HeaderResult b d s (along b s (headerRows b d)) := by
  have offset : s.regs.regs 2#5 + s.regs.regs 5#5 = d := dest
  have valid (i : Nat) (hi : i < 11) : s.mem.canWrite (d + BitVec.ofNat 64 i) 1 = true := permit i hi
  have w0 : s.mem.canWrite (d) 1 = true := by simpa using valid 0 (by decide)
  have w1 : s.mem.canWrite (d + 1#64) 1 = true := valid 1 (by decide)
  have w2 : s.mem.canWrite (d + 2#64) 1 = true := valid 2 (by decide)
  have w3 : s.mem.canWrite (d + 3#64) 1 = true := valid 3 (by decide)
  have w4 : s.mem.canWrite (d + 4#64) 1 = true := valid 4 (by decide)
  have w5 : s.mem.canWrite (d + 5#64) 1 = true := valid 5 (by decide)
  have w6 : s.mem.canWrite (d + 6#64) 1 = true := valid 6 (by decide)
  have w7 : s.mem.canWrite (d + 7#64) 1 = true := valid 7 (by decide)
  have w8 : s.mem.canWrite (d + 8#64) 1 = true := valid 8 (by decide)
  have w9 : s.mem.canWrite (d + 9#64) 1 = true := valid 9 (by decide)
  have w10 : s.mem.canWrite (d + 10#64) 1 = true := valid 10 (by decide)
  constructor <;>
    simp (config := {decide := true, maxSteps := 1000000}) [along, plan, scalar, headerRows, bare,
      writing, plain, writeEvent, headerMemory, pc, offset, low, high, observe, instructions,
      evalAddrMode, allowed, use, atOffset, reg, g, State.setPC, State.setMem, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, writePermSame, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]

theorem headerPerm (m : Memory) (d n : Word) : (headerMemory m d n).perm = m.perm := by
  funext p
  simp only [headerMemory, permUnchanged]

theorem headerSourcePerm (m : Memory) (d n q : Word) (h : m.canRead q 1 = true) :
    (headerMemory m d n).canRead q 1 = true := by
  unfold headerMemory
  repeat apply readPermPreserved
  exact h

theorem headerOutside (m : Memory) (d n q : Word) (apart : ∀ i < 11, q ≠ atOffset d i) :
    (headerMemory m d n).read8 q = m.read8 q := by
  unfold headerMemory
  repeat rw [readUnchanged _ _ _ _ (apart _ (by decide))]

private theorem lowEq (n : Word) :
    UInt8.ofBitVec (low n) = UInt8.ofNat n.toNat := rfl

private theorem highEq (n : Word) :
    UInt8.ofBitVec (high n) = UInt8.ofNat (n.toNat / 256) := by
  rw [high, lowEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem headerBytes (m : Memory) (d n : Word) (small : n.toNat ≤ 512)
    (distinct : ∀ i < 11, ∀ j < 11, atOffset d i = atOffset d j → i = j) :
    snapshot (headerMemory m d n).read8 d 11 = header n.toNat := by
  have add5 : (n + 5#64).toNat = n.toNat + 5 := by
    rw [BitVec.toNat_add, show (5#64).toNat = 5 by decide, Nat.mod_eq_of_lt (by omega)]
  have add9 : (n + 9#64).toNat = n.toNat + 9 := by
    rw [BitVec.toNat_add, show (9#64).toNat = 9 by decide, Nat.mod_eq_of_lt (by omega)]
  have neq (i j : Nat) (hi : i < 11) (hj : j < 11) (hne : i ≠ j) : atOffset d i ≠ atOffset d j :=
    fun same => hne (distinct i hi j hj same)
  apply List.ext_getElem
  · rw [snapshot_length, header_length]
  · intro i hi hj
    rw [snapshot_length] at hi
    have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [snapshot_item]
      simp only [headerMemory]
      repeat first
      | rw [readWritten]
      | rw [readUnchanged _ _ _ _ (neq _ _ (by decide) (by decide) (by decide))]
      simp [header, u24, lowEq, highEq, add5, add9]

end Quic.CertMessage.ARM64
