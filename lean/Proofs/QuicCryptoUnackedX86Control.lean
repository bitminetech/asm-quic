import Proofs.QuicCryptoUnackedX86Ring

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

theorem atSite_eq (base : Address) (i : Fin offsets.length) : atSite base i = site base i.val := by
  unfold atSite site
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  rfl

theorem stepLocal {base stop : Address} {s t : Cpu} {i : Nat} (hi : i < offsets.length)
    (ready : Ready base stop s) (here : s.rip = site base i)
    {ins : Instr} (dec : (encodings[i]'(by exact hi)).2 = ins)
    {event : Access} (obs : observe ins s = event)
    (eff : step ins s = t) : Walk base stop [event] s t := by
  exact atStep (i := ⟨i,hi⟩) ready ((atSite_eq base _).symm ▸ here)
    (dec.symm ▸ obs) (dec.symm ▸ eff)

theorem branchEffect (s : Cpu) (cc : Cc) (disp : Val) (n : Nat)
    (live : s.ms = none) (safe : canonical (address s.rip n + disp) = true) :
    step ⟨.jcc cc disp, n⟩ s = {s with rip := (if cc.eval s.flags then address s.rip n + disp else address s.rip n)} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, address] at *
  split <;> simp_all

theorem jumpEffect (s : Cpu) (disp : Val) (n : Nat)
    (live : s.ms = none) (safe : canonical (address s.rip n + disp) = true) :
    step ⟨.jmp (.rel disp), n⟩ s = {s with rip := address s.rip n + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, address] at *
  simp_all

theorem stepBranch {base stop : Address} {s : Cpu} {i j k : Nat}
    (hi : i < offsets.length) (cc : Cc) (disp : Val) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.jcc cc disp, n⟩)
    (ready : Ready base stop s) (here : s.rip = site base i)
    (fall : address (site base i) n = site base k)
    (taken : address (site base i) n + disp = site base j)
    (safe : canonical (site base j) = true) :
    Walk base stop [idle base i n] s
      {s with rip := site base (if cc.eval s.flags then j else k)} := by
  apply stepLocal (hi := hi) ready here ins
  · simp [observe, idle, here]
  · have check : canonical (address s.rip n + disp) = true := by rwa [here, taken]
    rw [branchEffect _ _ _ _ ready.live check, here, taken, fall]
    split <;> rfl

theorem cmpEffect (s : Cpu) (sz : Size) (a b : Operand) (n : Nat) (live : s.ms = none)
    (valid : (Op.bin .cmp sz a b).lockIllegal = false) (form : wellFormed2 a b = true) :
    step ⟨.bin .cmp sz a b, n⟩ s =
      let pc := address s.rip n
      flagsAt s (Flags.sub sz (s.readOperand sz pc a) (s.readOperand sz pc b) s.flags) pc := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    valid, form, Bool.not_true]
  rfl

theorem cmpQ (s : Cpu) (a b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), n⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags) (address s.rip n) := by
  rw [cmpEffect _ _ _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, allOnes]

theorem equalQ (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask,
    allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem belowQ (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, allOnes]

theorem cmovQ (s : Cpu) (cc : Cc) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.cmov cc .q dst (.reg src), n⟩ s =
      set s dst (if cc.eval s.flags then s.regs.get src else s.regs.get dst) (address s.rip n) := by
  simp [set, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.trunc, Value.writeView, Size.mask, allOnes, address]

def decAt (s : Cpu) (sz : Size) (d : GPR) (pc : Val) : Cpu :=
  let x := s.getReg sz d
  ((s.setFlags (Flags.dec sz x s.flags)).setReg sz d (Flags.subResult sz x 1)).setRip pc

theorem decEffect (s : Cpu) (sz : Size) (d : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.un .dec sz (.reg d), n⟩ s = decAt s sz d (address s.rip n) := by
  simp [decAt, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, address, Value.trunc, Flags.subResult]


def subOne (s : Cpu) (d : GPR) (pc : Val) : Cpu :=
  let x := s.regs.get d
  set (flagsAt s (Flags.dec .q x s.flags) pc) d (x - 1) pc

theorem decQ (s : Cpu) (d : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg d), n⟩ s = subOne s d (address s.rip n) := by
  rw [decEffect _ _ _ _ live]
  simp [decAt, subOne, set, flagsAt, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, Value.writeView, allOnes, Flags.subResult]

theorem decZero (x : Val) (f : Flags) :
    (Flags.dec .q x f).zf = (x - 1 == 0#64) := by
  simp [Flags.dec, Flags.fromResult, Flags.sub, Flags.subResult, Value.isZero, Value.trunc,
    Size.mask, allOnes]

theorem localPC (base : Val) (i k n : Nat)
    (delta : BitVec 64) (off : BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 n + delta =
      BitVec.ofNat 64 offsets[k]!) :
    address (site base i) n + delta = site base k := by
  simp only [address, site, BitVec.add_assoc, off]

theorem keepControlled {s t : Cpu} {changed : List GPR} (keep : Kept s t changed)
    (scratch : ∀ r ∈ changed, r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .rdi ∨
      r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rbx)
    (df : t.flags.df = s.flags.df) (bits : t.oracle.bits = s.oracle.bits)
    (fr : {t with
       regs := s.regs
       flags := s.flags
       rip := s.rip
       mem := s.mem
       oracle := s.oracle} = s) : controlled s t := by
  refine ⟨keep .rsp (by intro h; have := scratch .rsp h; simp at this),
    keep .rdx (by intro h; have := scratch .rdx h; simp at this), ?_, df, bits, fr⟩
  intro r a b c d e f g h i
  apply keep
  intro member
  exact (scratch r member).elim a fun h0 =>
    h0.elim b fun h1 => h1.elim c fun h2 => h2.elim d fun h3 =>
    h3.elim e fun h4 => h4.elim f fun h5 => h5.elim g fun h6 => h6.elim h i


theorem memoryByte (s : Cpu) (base : GPR) (disp : Val) (pc : Val) :
    s.readOperand .b pc (.mem {base := some base, disp := disp}) =
      (s.mem.read (s.regs.get base + disp)).setWidth 64 := by
  simp [Cpu.readOperand, Cpu.readMem, Mem.readSize, Mem.readN, Size.bytes,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem trimByte (v : BitVec 64) : v &&& 255#64 = (v.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
  change v.toNat &&& (2^8-1) = v.toNat % 2^8 % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : v.toNat % 2^8 < 2^64)]

theorem compareByteZero (a b : BitVec 8) (f : Flags) :
    (Flags.sub .b (a.setWidth 64) (b.setWidth 64) f).zf = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc,
    Size.mask, beq_iff_eq, trimByte]
  rw [BitVec.toNat_eq, BitVec.toNat_eq (x := a)]
  change ((a.setWidth 64 - b.setWidth 64) &&& 255#64 &&& 255#64).toNat =
    (0#64).toNat ↔ a.toNat = b.toNat
  simp only [trimByte, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ar := a.isLt
  have br := b.isLt
  omega

theorem minLT (best candidate : UInt64) :
    (if candidate.toBitVec.toNat < best.toBitVec.toNat then candidate.toBitVec else best.toBitVec) =
      (min best candidate).toBitVec := by
  change _ = (if best ≤ candidate then best else candidate).toBitVec
  by_cases small : best ≤ candidate
  · have no : ¬ candidate.toBitVec.toNat < best.toBitVec.toNat := by
      simp only [UInt64.toNat_toBitVec]
      exact Nat.not_lt.mpr small
    rw [if_neg no, if_pos small]
  · have yes : candidate.toBitVec.toNat < best.toBitVec.toNat := by
      simp only [UInt64.toNat_toBitVec]
      exact Nat.lt_of_not_ge small
    rw [if_pos yes, if_neg small]

theorem shiftLow48 (w : BitVec 64) :
    (w <<< (16 : Nat)) >>> (16 : Nat) = w &&& 0xffffffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  have off : 16 + i - 16 = i := by omega
  have le : decide (16 ≤ 16 + i) = true := by simp
  have mask : (0xffffffffffff#64).getLsbD i = decide (i < 48) := by
    change (BitVec.allOnes 48 |>.setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp only [hi, decide_true, Bool.true_and]
  by_cases inner : i < 48
  · have inside : 16 + i < 64 := by omega
    simp [off, le, mask, inner, inside]
  · have outside : 64 ≤ 16 + i := by omega
    simp [off, le, mask, inner, show ¬ 16 + i < 64 by omega]

end Quic.CryptoUnacked.X86_64
