import Proofs.QuicCertMessageX86_64Walk

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def headerRows (b d : Val) : List Row :=
  [bare b 15,
   writing b 16 (atOffset d 0) 1,
   writing b 17 (atOffset d 1) 1,
   bare b 18,
   writing b 19 (atOffset d 3) 1,
   bare b 20,
   writing b 21 (atOffset d 2) 1,
   writing b 22 (atOffset d 4) 1,
   writing b 23 (atOffset d 5) 1,
   bare b 24,
   writing b 25 (atOffset d 7) 1,
   bare b 26,
   writing b 27 (atOffset d 6) 1,
   writing b 28 (atOffset d 8) 1,
   writing b 29 (atOffset d 10) 1,
   bare b 30,
   bare b 31,
   writing b 32 (atOffset d 9) 1,
   bare b 33]

def low (n : Val) : Byte := n.setWidth 8
def high (n : Val) : Byte := low (n >>> 8)

def headerMemory (m : Mem) (d n : Val) : Mem :=
  let put := fun (m : Mem) i v => m.write (atOffset d i) v
  put (put (put (put (put (put (put (put (put (put (put m
    0 11) 1 0) 3 (low (n + 9))) 2 (high (n + 9))) 4 0) 5 0)
    7 (low (n + 5))) 6 (high (n + 5))) 8 0) 10 (low n)) 9 (high n)

structure HeaderResult (b d : Val) (s t : Cpu) : Prop where
  worked : plan b (headerRows b d) s t
  pc : t.rip = site b 34
  destination : t.regs.rdx = atOffset d 11
  source : t.regs.rdi = s.regs.rdi
  output : t.regs.rcx = s.regs.rcx
  count : t.regs.rax = s.regs.rax
  total : t.regs.r10 = s.regs.r10
  stack : t.regs.rsp = s.regs.rsp
  memory : t.mem = headerMemory s.mem d s.regs.rax

theorem emitHeader (pc : s.rip = site b 15) (dest : s.regs.rdx + s.regs.r8 = d) :
    HeaderResult b d s (along b s (headerRows b d)) := by
  constructor <;>
    simp (config := {decide := true, maxSteps := 1000000}) [along, plan, scalar, headerRows, bare,
      writing, plain, writeAt, headerMemory, pc, dest, low, high, observe, selected, encodings,
      offsets, width, site, ReturnCanonical, shiftRight, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get,
      Ea.addr, Ea.offset, atOffset]

theorem headerOutside (m : Mem) (d n q : Val) (apart : ∀ i < 11, q ≠ atOffset d i) :
    (headerMemory m d n).read q = m.read q := by
  unfold headerMemory
  repeat rw [Mem.read_write_ne _ _ _ _ (apart _ (by decide))]

private theorem lowEq (n : Val) :
    UInt8.ofBitVec (low n) = UInt8.ofNat n.toNat := rfl

private theorem highEq (n : Val) :
    UInt8.ofBitVec (high n) = UInt8.ofNat (n.toNat / 256) := by
  rw [high, lowEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem headerBytes (m : Mem) (d n : Val) (small : n.toNat ≤ 512)
    (distinct : ∀ i < 11, ∀ j < 11, atOffset d i = atOffset d j → i = j) :
    snapshot (headerMemory m d n).read d 11 = header n.toNat := by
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
      | rw [Mem.read_write_eq]
      | rw [Mem.read_write_ne _ _ _ _ (neq _ _ (by decide) (by decide) (by decide))]
      simp [header, u24, lowEq, highEq, add5, add9]

end Quic.CertMessage.X86_64
