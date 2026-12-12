import Proofs.QuicCryptoUnackedX86Fetch
import Proofs.QuicCryptoUnackedWords

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def site (base : Address) (i : Nat) : Address := address base offsets[i]!

def idle (base : Address) (i n : Nat) : Access := ⟨site base i, n, none, none⟩

def readAt (base : Address) (i n : Nat) (a : Address) (size : Nat := 8) : Access :=
  ⟨site base i, n, some (a, size), none⟩

def writeAt (base : Address) (i n : Nat) (a : Address) : Access :=
  ⟨site base i, n, none, some (a, 8)⟩

theorem readyEntry {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) : Ready l.actualEntry (returnPC l) s.machine := by
  refine ⟨h.image, h.live, ?_⟩
  intro i eq
  have check : ∀ j : Fin offsets.length, offsets[j.val] + 1 ≤ x86Image.length := by
    decide +kernel
  have fitsCode : fits ⟨l.actualEntry, x86Image.length⟩ (atSite l.actualEntry i) 1 := by
    exact address_fits _ h.geometry.1 _ _ (by decide) (check i)
  apply h.geometry.2.2.2.2.2
  change (Region.mk l.actualEntry x86Image.length).Contains (returnPC l)
  rw [← eq]
  exact Fits.contains fitsCode (by decide)

theorem siteCanonical {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) (i : Fin offsets.length) : canonical (atSite l.actualEntry i) = true := by
  have check : ∀ j : Fin offsets.length, offsets[j.val] + 1 ≤ x86Image.length := by
    decide +kernel
  have fitsCode : fits ⟨l.actualEntry, x86Image.length⟩ (atSite l.actualEntry i) 1 := by
    exact address_fits _ h.geometry.1 _ _ (by decide) (check i)
  exact h.canonicalCode _ (.inl (Fits.contains fitsCode (by decide)))

theorem imageLinked : image = x86Image := by decide +kernel

theorem readSize_q (m : Mem) (p : Address) : m.readSize .q p = readWord m.read p := by
  rw [readWord_concat]
  simp [Mem.readSize, Mem.readN, Size.bytes, address]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      bv_omega
    rw [equality]
    exact apart (i+1) (by omega)

theorem stackApart {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {r : Region}
    (member : r ∈ [s.layout.stateRegion, s.layout.requestRegion, ⟨l.actualEntry, x86Image.length⟩,
      ⟨l.actualCall, (callerBytes os.profile).length⟩]) :
    (Region.mk (s.machine.regs.rsp - 8) 8).Disjoint r := by
  have stack := h.geometry.2.2.2.2.1 r member
  cases os <;>
    simp [stackRegion, OS.profile, key, publicKey] at stack
  all_goals
    intro p loc
    apply stack p
    constructor
    · exact loc.1
    · have bound := loc.2
      change p.toNat < (s.machine.regs.rsp - 8).toNat + 16
      change p.toNat < (s.machine.regs.rsp - 8).toNat + 8 at bound
      omega

theorem loadQ (s : Cpu) (d src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some src, disp := disp}), n⟩ s =
      {s with
        regs := s.regs.set d (s.mem.readSize .q (s.regs.get src + disp))
        rip := address s.rip n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.trunc, Size.mask, Value.writeView, address]

theorem pushRbx (s : Cpu) (live : s.ms = none) :
    step ⟨.push .q (.reg .rbx), 1⟩ s =
      {s with
        regs := s.regs.set .rsp (s.regs.rsp - 8)
        mem := s.mem.writeSize .q (s.regs.rsp - 8) s.regs.rbx
        rip := address s.rip 1} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.push,
    Cpu.readOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
    Value.trunc, Size.bytes, Size.mask, Value.writeView, address]
  exact congrArg (s.mem.writeSize .q (s.regs.rsp - 8)) BitVec.and_allOnes

theorem keepImage {base ptr v : Address} {m : Mem}
    (img : HasImage base m) (apart : ∀ i < image.length, ∀ j < 8, address ptr j ≠ address base i) :
    HasImage base (m.writeSize .q ptr v) := by
  intro i hi
  rw [← img i hi]
  have same := writeN_other m ptr (address base i) v 8 fun j hj => (apart i hi j hj).symm
  exact same

private theorem signedWord (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

theorem strideLow (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signedWord, signedWord]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

end Quic.CryptoUnacked.X86_64
