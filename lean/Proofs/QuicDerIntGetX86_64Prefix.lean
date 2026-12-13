import Proofs.QuicDerIntGetX86_64Steps
import Proofs.QuicDerIntGetControl

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def instructionSite (base : Address) (i : Nat) : Address := address base offsets[i]!

def join {base s t u head tail}
    (first : Executes base head s t) (rest : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop _ => exact rest
  | next live fetch _ ih => exact .next live fetch (ih rest)

def prefixSites : Path → List Nat
  | .needNext => [0, 1]
  | .needMagnitude => [0, 1, 2, 3]
  | .offset => [0, 1, 2, 3, 4, 5, 6, 7]
  | .short => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  | .tag => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  | .empty => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | .long => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  | .truncated => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  | .negative => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  | .zero => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  | .unnecessary => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
  | .accepted true => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
  | .oversized => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35]
  | .accepted false => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35]
def prefixEvent (p : Public) (i : Nat) : Access :=
  match i with
  | 0 => readAt p.entry 0 (address p.bounds 16) 8
  | 2 => readAt p.entry 11 (address p.bounds 24) 8
  | 4 => readAt p.entry 22 (address p.bounds 8) 8
  | 5 => readAt p.entry 26 p.bounds 8
  | 12 => readAt p.entry 54 (address p.input p.start) 1
  | 14 => readAt p.entry 63 (address p.input (p.start+1)) 1
  | 23 => readAt p.entry 92 (address p.input (p.start+2)) 1
  | 30 => readAt p.entry 116 (address p.input (p.start+3)) 1
  | _ => event p.entry offsets[i]!

def Plan (p : Public) : List Nat → Cpu → Cpu → Prop
  | [], s, t => s = t
  | i :: rest, s, t =>
    ∃ hi : i < encodings.length,
      s.rip = address p.entry (offset ⟨i, hi⟩) ∧
      s.ms = (scalar p.entry s i).ms ∧
      s.mem = (scalar p.entry s i).mem ∧ s.regs.rsp = (scalar p.entry s i).regs.rsp ∧
      observe (inst ⟨i, hi⟩) s = prefixEvent p i ∧
      Plan p rest (scalar p.entry s i) t

def along (base : Address) : List Nat → Cpu → Cpu
  | [], s => s
  | i :: rest, s => along base rest (scalar base s i)

theorem planExec (p : Public) (is : List Nat) (s t : Cpu)
    (h : Plan p is s t) (live : s.ms = none) (image : HasImage p.entry s.mem)
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Executes p.entry (is.map (prefixEvent p)) s t ∧ t.mem = s.mem ∧
      t.regs.rsp = s.regs.rsp ∧ t.ms = none := by
  induction is generalizing s with
  | nil =>
    have eq : s = t := h
    subst t
    exact ⟨.stop _, rfl, rfl, live⟩
  | cons i is ih =>
    obtain ⟨hi, pc, sameLive, sameMem, sameStack, obs, tail⟩ := h
    have fetch := fetchImage p.entry s ⟨i, hi⟩ image pc
    have one := scalar_step p.entry s ⟨i, hi⟩ pc live code ret
    have ⟨run, tm, ts, tl⟩ := ih _ tail (sameLive.symm.trans live) (sameMem ▸ image)
      (by rwa [← sameMem, ← sameStack])
    rw [← one] at run
    have all := Executes.next live fetch run
    rw [obs] at all
    exact ⟨all, tm.trans sameMem.symm, ts.trans sameStack.symm, tl⟩

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes
@[simp] theorem compareExpectedTag (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, qMask, ← BitVec.toNat_inj]
  have ha := a.isLt
  have hb := b.isLt
  omega

@[simp] theorem compareBelow (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]

@[simp] theorem compareAbove (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.isZero, Value.uval, Value.trunc, Size.mask, qMask]
  bv_omega


@[simp] theorem compareEqual (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a.toNat = b.toNat) := by
  have h := compareExpectedTag a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (Flags.sub .q a b f).zf = _
  by_cases eq : a.toNat = b.toNat <;> simp [eq] at h ⊢ <;> exact h

@[simp] theorem compareAboveEqual (a b : Address) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  have h := compareBelow a b f
  change (Flags.sub .q a b f).cf = _ at h
  change (!((Flags.sub .q a b f).cf)) = _
  rw [h]
  by_cases eq : a.toNat < b.toNat <;> simp [eq, Nat.not_le.mpr, Nat.le_of_not_gt]

@[simp] theorem logicZero (a : Address) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q a af f) = decide (a.toNat = 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    qMask]
  apply Bool.eq_iff_iff.mpr
  simp [← BitVec.toNat_inj]

@[simp] theorem logicNonzero (a : Address) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q a af f) = decide (a.toNat ≠ 0) := by
  have h := logicZero a af f
  change (Flags.logic .q a af f).zf = _ at h
  change (!((Flags.logic .q a af f).zf)) = _
  rw [h]
  by_cases hz : a.toNat = 0 <;> simp [hz]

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

@[simp] theorem compareTag (a : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (a.setWidth 64) 2#64 f) = decide (a.toNat ≠ 2) := by
  change (!(Flags.sub .b (a.setWidth 64) ((2#8).setWidth 64) f).zf) = _
  rw [compareByteZero]
  apply Bool.eq_iff_iff.mpr
  simp [← BitVec.toNat_inj]

@[simp] theorem byteWordNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  have hi := a.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2^64)]

private theorem byteAt {os : OS} (l : Load os.profile) (s : Cpu) (j : Nat)
    (h : (key (os := os) l s).start + j < (key (os := os) l s).count) :
    (key (os := os) l s).octet j =
      UInt8.ofBitVec (s.mem.read (address s.regs.rdi ((key (os := os) l s).start + j))) := by
  let p := key (os := os) l s
  have hi : p.start + j < p.bytes.length := by
    rw [show p.bytes.length = p.count from slice_length _ _ _]
    exact h
  change p.bytes[p.start+j]?.getD 0 = _
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact slice_get _ _ _ _ h


def StopPC (base : Address) : Path → Address
  | .needNext | .needMagnitude => address base 209
  | .accepted _ => address base 138
  | _ => address base 199

structure PrefixResult (p : Public) (s t : Cpu) : Prop where
  plan : Plan p (prefixSites (path p)) s t
  pc : t.rip = StopPC p.entry (path p)
  input : ∀ b, path p = .accepted b → t.regs.rdi = address p.input (p.start + 2)
  start : ∀ b, path p = .accepted b → t.regs.r8 = BitVec.ofNat 64 p.start
  width : ∀ b, path p = .accepted b → t.regs.r10 = BitVec.ofNat 64 p.lengthOctet
  next : t.regs.rdx = p.next
  magnitude : t.regs.rcx = p.magnitude
private theorem wordNat {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem wordSub {n k : Nat} (h : n < 2^64) (hk : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  apply BitVec.eq_of_toNat_eq
  have hk' : k < 2^64 := by omega
  have hnk : n-k < 2^64 := by omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [wordNat hk', wordNat h]; exact hk)),
    wordNat h, wordNat hk', wordNat hnk]

theorem verifyPrefix {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) :
    let p := key (os := os) l g.cpu
    PrefixResult p g.cpu (along p.entry (prefixSites (path p)) g.cpu) := by
  dsimp only
  let s := g.cpu
  let p := key (os := os) l s
  change PrefixResult p s (along p.entry (prefixSites (path p)) s)
  have pc : s.rip = address p.entry 0 := by simpa [address] using h.pc
  have ptr0 : s.regs.rdi = p.input := rfl
  have ptr1 : s.regs.rsi = p.bounds := rfl
  have ptr2 : s.regs.rdx = p.next := rfl
  have ptr3 : s.regs.rcx = p.magnitude := rfl
  have countBound : p.count < 2^64 := (s.mem.readSize .q p.bounds).isLt
  have startBound : p.start < 2^64 := (s.mem.readSize .q (address p.bounds 8)).isLt
  have nextBound : p.nextCapacity < 2^64 := (s.mem.readSize .q (address p.bounds 16)).isLt
  have magnitudeBound : p.magnitudeCapacity < 2^64 := (s.mem.readSize .q (address p.bounds 24)).isLt
  have lenBound : p.lengthOctet < 2^64 := Nat.lt_trans (p.octet 1).toNat_lt (by decide)
  have b0 : s.mem.readSize .q p.bounds = BitVec.ofNat 64 p.count := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat countBound]
    rfl
  have b1 : s.mem.readSize .q (address p.bounds 8) = BitVec.ofNat 64 p.start := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat startBound]
    rfl
  have b2 : s.mem.readSize .q (address p.bounds 16) = BitVec.ofNat 64 p.nextCapacity := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat nextBound]
    rfl
  have b3 : s.mem.readSize .q (address p.bounds 24) = BitVec.ofNat 64 p.magnitudeCapacity := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat magnitudeBound]
    rfl
  have atByte (j : Nat) (hj : j < (path p).readCount) :
      (s.mem.read (address p.input (p.start+j))).setWidth 64 =
        BitVec.ofNat 64 (p.octet j).toNat := by
    rw [byteAt l s j (path_reads p hj)]
    exact (BitVec.ofNat_toNat 64 _).symm
  have anOctet (j : Nat) (hj : j < (path p).readCount) :
      (s.mem.read (address p.input (p.start + j))).toNat = (p.octet j).toNat :=
    congrArg UInt8.toNat (byteAt l s j (path_reads p hj)).symm
  have tagFlag (hj : 0 < (path p).readCount) (f : Flags) :
      Cc.ne.eval (Flags.sub .b
        ((s.mem.read (address p.input p.start)).setWidth 64) 2#64 f) =
          decide (p.octet 0 ≠ 2) := by
    have oct := anOctet 0 hj
    rw [Nat.add_zero] at oct
    have eq : (p.octet 0).toNat ≠ 2 ↔ p.octet 0 ≠ 2 :=
      ⟨fun h q => h (congrArg UInt8.toNat q), fun h q => h (UInt8.toNat.inj q)⟩
    rw [compareTag, oct]
    simp [eq]
  simp [address] at tagFlag
  by_cases nextSmall : p.nextCapacity < 8
  · have chosen : path p = .needNext := by simp [path, nextSmall]
    simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3
    rw [chosen]
    constructor <;>
      simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
        address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound,
        nextSmall] <;> try omega
  · by_cases magnitudeSmall : p.magnitudeCapacity < 32
    · have chosen : path p = .needMagnitude := by simp [path, nextSmall, magnitudeSmall]
      simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3
      rw [chosen]
      constructor <;>
        simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
          address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound,
          nextSmall, magnitudeSmall] <;> try omega
    · by_cases badOffset : p.count < p.start
      · have chosen : path p = .offset := by simp [path, nextSmall, magnitudeSmall, badOffset]
        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3
        rw [chosen]
        constructor <;>
          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound,
            nextSmall, magnitudeSmall, badOffset] <;> try omega
      · by_cases short : p.count - p.start < 3
        · have chosen : path p = .short := by simp [path, nextSmall, magnitudeSmall, badOffset, short]
          have ordered : p.start ≤ p.count := by omega
          have restBound : p.count - p.start < 2^64 := by omega
          have roomBound : p.count - p.start - 2 < 2^64 := by omega
          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3
          rw [chosen]
          constructor <;>
            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound,
              ordered, restBound, roomBound, nextSmall, magnitudeSmall, badOffset, short] <;> try omega
        · by_cases badTag : p.octet 0 ≠ 2
          · have chosen : path p = .tag := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag]

            have tag := tagFlag (by rw [chosen]; decide)
            have nat0 := anOctet 0 (by rw [chosen]; decide)
            have longEnough : 2 ≤ p.count - p.start := by omega
            have ordered : p.start ≤ p.count := by omega
            have restBound : p.count - p.start < 2^64 := by omega
            have roomBound : p.count - p.start - 2 < 2^64 := by omega
            have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
            have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
              apply congrArg Not
              exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
            simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat0
            rw [chosen]
            constructor <;>
              simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0,
                longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, nextSmall, magnitudeSmall, badOffset, short, badTag] <;> try omega
          · by_cases empty : p.lengthOctet = 0
            · have chosen : path p = .empty := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty]

              have tag := tagFlag (by rw [chosen]; decide)
              have nat0 := anOctet 0 (by rw [chosen]; decide)

              have oct1 := atByte 1 (by rw [chosen]; decide)
              have nat1 := anOctet 1 (by rw [chosen]; decide)
              change _ = p.lengthOctet at nat1
              change _ = BitVec.ofNat 64 p.lengthOctet at oct1
              have longEnough : 2 ≤ p.count - p.start := by omega
              have ordered : p.start ≤ p.count := by omega
              have restBound : p.count - p.start < 2^64 := by omega
              have roomBound : p.count - p.start - 2 < 2^64 := by omega
              have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
              have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                apply congrArg Not
                exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
              simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat1 oct1  nat0
              rw [chosen]
              constructor <;>
                simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                  address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1,
                  longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, nextSmall, magnitudeSmall, badOffset, short, badTag, empty] <;> try omega
            · by_cases long : 33 < p.lengthOctet
              · have chosen : path p = .long := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long]

                have tag := tagFlag (by rw [chosen]; decide)
                have nat0 := anOctet 0 (by rw [chosen]; decide)

                have oct1 := atByte 1 (by rw [chosen]; decide)
                have nat1 := anOctet 1 (by rw [chosen]; decide)
                change _ = p.lengthOctet at nat1
                change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                have longEnough : 2 ≤ p.count - p.start := by omega
                have ordered : p.start ≤ p.count := by omega
                have restBound : p.count - p.start < 2^64 := by omega
                have roomBound : p.count - p.start - 2 < 2^64 := by omega
                have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                  apply congrArg Not
                  exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat1 oct1  nat0
                rw [chosen]
                constructor <;>
                  simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                    address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1,
                    longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long] <;> try omega
              · by_cases truncated : p.count - p.start - 2 < p.lengthOctet
                · have chosen : path p = .truncated := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated]

                  have tag := tagFlag (by rw [chosen]; decide)
                  have nat0 := anOctet 0 (by rw [chosen]; decide)

                  have oct1 := atByte 1 (by rw [chosen]; decide)
                  have nat1 := anOctet 1 (by rw [chosen]; decide)
                  change _ = p.lengthOctet at nat1
                  change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                  have longEnough : 2 ≤ p.count - p.start := by omega
                  have ordered : p.start ≤ p.count := by omega
                  have restBound : p.count - p.start < 2^64 := by omega
                  have roomBound : p.count - p.start - 2 < 2^64 := by omega
                  have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                  have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                    apply congrArg Not
                    exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                  simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat1 oct1  nat0
                  rw [chosen]
                  constructor <;>
                    simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                      address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1,
                      longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated] <;> try omega
                · by_cases negative : 128 ≤ (p.octet 2).toNat
                  · have chosen : path p = .negative := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative]

                    have tag := tagFlag (by rw [chosen]; decide)
                    have nat0 := anOctet 0 (by rw [chosen]; decide)

                    have oct1 := atByte 1 (by rw [chosen]; decide)
                    have nat1 := anOctet 1 (by rw [chosen]; decide)
                    change _ = p.lengthOctet at nat1
                    change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                    have oct2 := atByte 2 (by rw [chosen]; decide)
                    have nat2 := anOctet 2 (by rw [chosen]; decide)
                    have longEnough : 2 ≤ p.count - p.start := by omega
                    have ordered : p.start ≤ p.count := by omega
                    have restBound : p.count - p.start < 2^64 := by omega
                    have roomBound : p.count - p.start - 2 < 2^64 := by omega
                    have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                    have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                      apply congrArg Not
                      exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                    have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                    have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                      exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                    simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat2 oct2  nat1 oct1  nat0
                    rw [chosen]
                    constructor <;>
                      simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                        address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2,
                        longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative] <;> try omega
                  · by_cases leading : p.octet 2 = 0
                    · by_cases zero : p.lengthOctet = 1
                      · have room : p.count - p.start - 2 ≠ 0 := by omega
                        have chosen : path p = .zero := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, room]

                        have tag := tagFlag (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)

                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                        have oct2 := atByte 2 (by rw [chosen]; decide)
                        have nat2 := anOctet 2 (by rw [chosen]; decide)
                        have longEnough : 2 ≤ p.count - p.start := by omega
                        have ordered : p.start ≤ p.count := by omega
                        have restBound : p.count - p.start < 2^64 := by omega
                        have roomBound : p.count - p.start - 2 < 2^64 := by omega
                        have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                        have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                          apply congrArg Not
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                        have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat2 oct2  nat1 oct1  nat0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2,
                            room, longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero] <;> try omega
                      · by_cases unnecessary : (p.octet 3).toNat < 128
                        · have chosen : path p = .unnecessary := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary]

                          have tag := tagFlag (by rw [chosen]; decide)
                          have nat0 := anOctet 0 (by rw [chosen]; decide)

                          have oct1 := atByte 1 (by rw [chosen]; decide)
                          have nat1 := anOctet 1 (by rw [chosen]; decide)
                          change _ = p.lengthOctet at nat1
                          change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                          have oct2 := atByte 2 (by rw [chosen]; decide)
                          have nat2 := anOctet 2 (by rw [chosen]; decide)

                          have oct3 := atByte 3 (by rw [chosen]; decide)
                          have nat3 := anOctet 3 (by rw [chosen]; decide)
                          have longEnough : 2 ≤ p.count - p.start := by omega
                          have ordered : p.start ≤ p.count := by omega
                          have restBound : p.count - p.start < 2^64 := by omega
                          have roomBound : p.count - p.start - 2 < 2^64 := by omega
                          have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                          have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                            apply congrArg Not
                            exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                          have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                          have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                            exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                          have secondBound : (p.octet 3).toNat < 2^64 := Nat.lt_trans (p.octet 3).toNat_lt (by decide)
                          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat3 oct3  nat2 oct2  nat1 oct1  nat0
                          rw [chosen]
                          constructor <;>
                            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2, oct3, nat3,
                              longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, secondBound, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary] <;> try omega
                        · have chosen : path p = .accepted true := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary]

                          have tag := tagFlag (by rw [chosen]; decide)
                          have nat0 := anOctet 0 (by rw [chosen]; decide)

                          have oct1 := atByte 1 (by rw [chosen]; decide)
                          have nat1 := anOctet 1 (by rw [chosen]; decide)
                          change _ = p.lengthOctet at nat1
                          change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                          have oct2 := atByte 2 (by rw [chosen]; decide)
                          have nat2 := anOctet 2 (by rw [chosen]; decide)

                          have oct3 := atByte 3 (by rw [chosen]; decide)
                          have nat3 := anOctet 3 (by rw [chosen]; decide)
                          have longEnough : 2 ≤ p.count - p.start := by omega
                          have ordered : p.start ≤ p.count := by omega
                          have restBound : p.count - p.start < 2^64 := by omega
                          have roomBound : p.count - p.start - 2 < 2^64 := by omega
                          have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                          have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                            apply congrArg Not
                            exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                          have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                          have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                            exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                          have secondBound : (p.octet 3).toNat < 2^64 := Nat.lt_trans (p.octet 3).toNat_lt (by decide)
                          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat3 oct3  nat2 oct2  nat1 oct1  nat0
                          rw [chosen]
                          constructor <;>
                            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2, oct3, nat3,
                              longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, secondBound, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary] <;> try omega
                    · by_cases oversized : 32 < p.lengthOctet
                      · have chosen : path p = .oversized := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized]

                        have tag := tagFlag (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)

                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                        have oct2 := atByte 2 (by rw [chosen]; decide)
                        have nat2 := anOctet 2 (by rw [chosen]; decide)
                        have longEnough : 2 ≤ p.count - p.start := by omega
                        have ordered : p.start ≤ p.count := by omega
                        have restBound : p.count - p.start < 2^64 := by omega
                        have roomBound : p.count - p.start - 2 < 2^64 := by omega
                        have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                        have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                          apply congrArg Not
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                        have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat2 oct2  nat1 oct1  nat0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2,
                            longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized] <;> try omega
                      · have chosen : path p = .accepted false := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized]

                        have tag := tagFlag (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)

                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1

                        have oct2 := atByte 2 (by rw [chosen]; decide)
                        have nat2 := anOctet 2 (by rw [chosen]; decide)
                        have longEnough : 2 ≤ p.count - p.start := by omega
                        have ordered : p.start ≤ p.count := by omega
                        have restBound : p.count - p.start < 2^64 := by omega
                        have roomBound : p.count - p.start - 2 < 2^64 := by omega
                        have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
                        have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
                          apply congrArg Not
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        have leadBound : (p.octet 2).toNat < 2^64 := Nat.lt_trans (p.octet 2).toNat_lt (by decide)
                        have nonzeroLead : ((p.octet 2).toNat = 0) = (p.octet 2 = 0) := by
                          exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at b1 b2 b3 nat2 oct2  nat1 oct1  nat0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observe, inst, offset, offsets, encodings, prefixEvent,
          atPC, reg, cmp, branch, write, arithmetic, logical, byteWord, Cpu.undefBit,
          Regs.get, Regs.set, Ea.addr, Ea.offset, Scale.toVal, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt,  b0, b1, b2, b3, countBound, startBound, nextBound, magnitudeBound, lenBound, nat0, oct1, nat1, oct2, nat2,
                            longEnough, ordered, restBound, roomBound, tagBound, tagTest, tag, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized] <;> try omega

end Quic.DerIntGet.X86_64
