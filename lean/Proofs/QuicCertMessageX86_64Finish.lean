import Proofs.QuicCertMessageX86_64Emit

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, Bool.true_and]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ atOffset (a + 1) i := by
      intro same
      unfold atOffset at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [writeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v

theorem wordRoundtrip (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v := by
  simpa [Mem.writeSize, Mem.readSize, Size.bytes] using writeReadShift 8 m a v (by decide)

theorem readSame (m : Mem) (p : Val) (v : Byte) : (m.write p v).read p = v := by
  simp [Mem.read, Mem.write]

def tailRows (b d written sp : Val) : List Row :=
  [writing b 40 (atOffset d 0) 1, writing b 41 (atOffset d 1) 1,
    writing b 42 written 8, bare b 43, reading b 44 sp 8]

def failureRows (b sp : Val) (code : Nat) : List Row :=
  if code = 1 then [bare b 45, reading b 46 sp 8] else [bare b 47, reading b 48 sp 8]

def tailMemory (m : Mem) (d written total : Val) : Mem :=
  ((m.write d 0).write (atOffset d 1) 0).writeSize .q written total

theorem tailOutside (m : Mem) (d written total q : Val)
    (none0 : q ≠ d) (none1 : q ≠ atOffset d 1)
    (noneW : ∀ i < 8, q ≠ atOffset written i) :
    (tailMemory m d written total).read q = m.read q := by
  rw [tailMemory, wordOther _ _ _ _ noneW, Mem.read_write_ne _ _ _ _ none1,
    Mem.read_write_ne _ _ _ _ none0]

theorem tailPlan (pc : s.rip = site b 40) (dest : s.regs.rdx = d) (pout : s.regs.rcx = w)
    (safeReturn : canonical resume = true)
    (link : (tailMemory s.mem d w s.regs.r10).readSize .q s.regs.rsp = resume) :
    let t := along b s (tailRows b d w s.regs.rsp)
    plan b (tailRows b d w s.regs.rsp) s t ∧ t.rip = resume ∧ t.regs.rax = 0 ∧
      t.regs.rsp = atOffset s.regs.rsp 8 ∧ t.mem = tailMemory s.mem d w s.regs.r10 := by
  unfold tailMemory at link
  change (((s.mem.write d 0).write (d + 1#64) 0).writeSize .q w s.regs.r10).readSize .q s.regs.rsp = resume at link
  simp (config := {decide := true}) [along, plan, tailRows, scalar, pc, dest, pout,
    observe, selected, encodings, offsets, plain, writeAt, readAt, writing, bare, reading, atOffset,
    Ea.addr, Ea.offset, Regs.set, Regs.get, site, ReturnCanonical, logic, Cpu.undefBit, Oracle.draw,
    tailMemory, link, safeReturn]
  exact ⟨(congrArg canonical link).trans safeReturn, link⟩

theorem failurePlan (pos : code = 1 ∨ code = 2)
    (pc : s.rip = site b (if code = 1 then 45 else 47))
    (safeReturn : canonical resume = true) (link : s.mem.readSize .q s.regs.rsp = resume) :
    let t := along b s (failureRows b s.regs.rsp code)
    plan b (failureRows b s.regs.rsp code) s t ∧ t.rip = resume ∧
      t.regs.rax = BitVec.ofNat 64 code ∧ t.regs.rsp = atOffset s.regs.rsp 8 ∧ t.mem = s.mem := by
  rcases pos with rfl | rfl <;>
    simp (config := {decide := true}) [along, plan, failureRows, scalar, pc, safeReturn, link, observe,
      selected, encodings, offsets, plain, readAt, bare, reading, atOffset, Ea.addr, Ea.offset,
      Regs.set, Regs.get, site, ReturnCanonical]

end Quic.CertMessage.X86_64
