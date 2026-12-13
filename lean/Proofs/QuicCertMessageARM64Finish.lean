import Proofs.QuicCertMessageARM64Emit

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline
set_option linter.unusedSimpArgs false

theorem wordRoundtrip (m : Memory) (a v : Word) : (m.write64 a v).read64 a = v := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem wordOther (m : Memory) (p q v : Word)
    (outside : ∀ i < 8, q ≠ atOffset p i) : (m.write64 p v).read8 q = m.read8 q := by
  have h₀ := outside 0 (by decide)
  have h₁ := outside 1 (by decide)
  have h₂ := outside 2 (by decide)
  have h₃ := outside 3 (by decide)
  have h₄ := outside 4 (by decide)
  have h₅ := outside 5 (by decide)
  have h₆ := outside 6 (by decide)
  have h₇ := outside 7 (by decide)
  simp [atOffset] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp [Memory.write64, Memory.write8, Memory.read8, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem wordPerm (m : Memory) (p v : Word) : (m.write64 p v).perm = m.perm := by
  funext a
  simp only [Memory.write64, permUnchanged]

theorem wordReadPerm (m : Memory) (p v q : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  simp only [Memory.write64, BitVec.add_zero]
  repeat apply readPermPreserved
  exact h

def tailRows (b d written : Word) : List Row :=
  [writing b 38 (atOffset d 0) 1, writing b 39 (atOffset d 1) 1,
    writing b 40 written 8, bare b 41, bare b 42]

def failureRows (b : Word) (code : Nat) : List Row :=
  if code = 1 then [bare b 43, bare b 44] else [bare b 45, bare b 46]

def tailMemory (m : Memory) (d written total : Word) : Memory :=
  ((m.write8 d 0).write8 (atOffset d 1) 0).write64 written total

theorem tailPlan (pc : s.pc = site b 38) (dest : reg s 2 = d) (pout : reg s 3 = w)
    (link : reg s 30 = resume) (w0 : s.mem.canWrite d 1 = true)
    (w1 : s.mem.canWrite (atOffset d 1) 1 = true) (ww : s.mem.canWrite w 8 = true) :
    let t := along b s (tailRows b d w)
    plan b (tailRows b d w) s t ∧ t.pc = resume ∧ reg t 0 = 0 ∧
      t.mem = tailMemory s.mem d w (reg s 7) := by
  have r2 : s.regs.regs 2#5 = d := dest
  have r3 : s.regs.regs 3#5 = w := pout
  have r30 : s.regs.regs 30#5 = resume := link
  have w1' : s.mem.canWrite (d + 1#64) 1 = true := w1
  have writeSame (m : Memory) (p : Word) (v : Byte) (q : Word) (n : Nat) :
      (m.write8 p v).canWrite q n = m.canWrite q n :=
    writePermUnchanged (funext (permUnchanged m p v)) q n
  simp [along, plan, tailRows, scalar, pc, r2, r3, r30, w0, w1', ww, writeSame, allowed,
    use, observe, instructions, evalAddrMode, plain, writeEvent, writing, bare, atOffset,
    State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, reg, g, tailMemory]

theorem failurePlan (pos : code = 1 ∨ code = 2)
    (pc : s.pc = site b (if code = 1 then 43 else 45)) (link : reg s 30 = resume) :
    let t := along b s (failureRows b code)
    plan b (failureRows b code) s t ∧ t.pc = resume ∧ reg t 0 = BitVec.ofNat 64 code ∧
      t.mem = s.mem := by
  have r30 : s.regs.regs 30#5 = resume := link
  rcases pos with rfl | rfl <;>
    simp [along, plan, failureRows, scalar, pc, r30, allowed, observe, instructions, bare, plain,
      State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, reg, g]

theorem tailOutside (m : Memory) (d written total q : Word)
    (none0 : q ≠ d) (none1 : q ≠ atOffset d 1)
    (noneW : ∀ i < 8, q ≠ atOffset written i) :
    (tailMemory m d written total).read8 q = m.read8 q := by
  rw [tailMemory, wordOther _ _ _ _ noneW, readUnchanged _ _ _ _ none1,
    readUnchanged _ _ _ _ none0]

theorem tailPerm (m : Memory) (d written total : Word) :
    (tailMemory m d written total).perm = m.perm := by
  funext q
  simp [tailMemory, wordPerm, permUnchanged]

end Quic.CertMessage.ARM64
