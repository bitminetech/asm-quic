import Proofs.QuicDerIntGetARM64Steps
import Proofs.QuicDerIntGetControl

set_option maxHeartbeats 12000000
set_option maxErrors 5

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def prefixSites : Path → List Nat
  | .needNext => [0, 1, 2]
  | .needMagnitude => [0, 1, 2, 3, 4, 5]
  | .offset => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | .short => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  | .tag => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | .empty => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  | .long => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  | .truncated => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  | .negative => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  | .zero => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
  | .unnecessary => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
  | .accepted true => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
  | .oversized => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 35, 36]
  | .accepted false => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 35, 36]

def prefixEvent (p : Public) (i : Nat) : Access :=
  match i with
  | 0 => readAt p.entry 0 (address p.bounds 16) 8
  | 3 => readAt p.entry 12 (address p.bounds 24) 8
  | 6 => readAt p.entry 24 (address p.bounds 8) 8
  | 7 => readAt p.entry 28 p.bounds 8
  | 14 => readAt p.entry 56 (address p.input p.start) 1
  | 17 => readAt p.entry 68 (address p.input (p.start+1)) 1
  | 25 => readAt p.entry 100 (address p.input (p.start+2)) 1
  | 31 => readAt p.entry 124 (address p.input (p.start+3)) 1
  | _ => event p.entry (4 * i)

/-- Straight-line plans keep the image and running state as explicit
invariants. The emitted observations are checked at every instruction. -/
def Plan (p : Public) : List Nat → State → State → Prop
  | [], s, t => s = t
  | i :: rest, s, t =>
    i < 64 ∧ s.pc = site p.entry i ∧ allowed s i ∧
    s.status = (scalar p.entry s i).status ∧
    s.mem = (scalar p.entry s i).mem ∧
    observation p.entry s i = prefixEvent p i ∧
    Plan p rest (scalar p.entry s i) t

def along (base : Address) : List Nat → State → State
  | [], s => s
  | i :: rest, s => along base rest (scalar base s i)

theorem planExec (p : Public) (is : List Nat) (s t : State)
    (h : Plan p is s t) (live : s.status = .Running) (image : HasImage p.entry s.mem) :
    Executes p.entry (is.map (prefixEvent p)) s t ∧ t.mem = s.mem ∧ t.status = .Running := by
  induction is generalizing s with
  | nil =>
    have eq : s = t := h
    subst t
    exact ⟨.stop _, rfl, live⟩
  | cons i is ih =>
    obtain ⟨hi, pc, grant, sameLive, sameMem, obs, tail⟩ := h
    have step := executesScalar p.entry s i hi pc grant image live
    have ⟨run, tm, tl⟩ := ih _ tail (sameLive.symm.trans live) (sameMem ▸ image)
    have all := join step run
    rw [obs] at all
    exact ⟨all, tm.trans sameMem.symm, tl⟩

@[simp] theorem cc64 (a b : BitVec 64) :
    ConditionHolds .CC (compare64 a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem cs64 (a b : BitVec 64) :
    ConditionHolds .CS (compare64 a b) = decide (b.toNat ≤ a.toNat) := by
  have h := cc64 a b
  change (!(compare64 a b).c) = _ at h
  change (compare64 a b).c = _
  by_cases v : a.toNat < b.toNat
  · simp [v] at h
    simpa [Nat.not_le.mpr v] using h
  · simp [v] at h
    simpa [Nat.le_of_not_gt v] using h

@[simp] theorem eq64 (a b : BitVec 64) :
    ConditionHolds .EQ (compare64 a b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, compare64, AddWithCarry64, ← BitVec.toNat_inj]
  have aMax := a.isLt
  have bMax := b.isLt
  omega

@[simp] theorem ne64 (a b : BitVec 64) :
    ConditionHolds .NE (compare64 a b) = decide (a.toNat ≠ b.toNat) := by
  change (!ConditionHolds .EQ (compare64 a b)) = _
  rw [eq64]
  by_cases h : a.toNat = b.toNat <;> simp [h]

@[simp] theorem hi64 (a b : BitVec 64) :
    ConditionHolds .HI (compare64 a b) = decide (b.toNat < a.toNat) := by
  change (ConditionHolds .CS (compare64 a b) &&
    !ConditionHolds .EQ (compare64 a b)) = _
  rw [cs64, eq64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem byteWord (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  have hi := a.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2^64)]

private theorem byteAt {os : OS} (l : Load os.profile) (s : State) (j : Nat)
    (h : (key (os := os) l s).start + j < (key (os := os) l s).count) :
    (key (os := os) l s).octet j =
      UInt8.ofBitVec (s.mem.read8 (address (r64 s .x0) ((key (os := os) l s).start + j))) := by
  let p := key (os := os) l s
  have hi : p.start + j < p.bytes.length := by
    rw [show p.bytes.length = p.count from slice_length _ _ _]
    exact h
  change p.bytes[p.start+j]?.getD 0 = _
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact slice_get _ _ _ _ h

def StopPC (base : Address) : Path → Address
  | .needNext | .needMagnitude => site base 62
  | .accepted _ => site base 37
  | _ => site base 59

structure PrefixResult (p : Public) (s t : State) : Prop where
  plan : Plan p (prefixSites (path p)) s t
  pc : t.pc = StopPC p.entry (path p)
  input : ∀ b, path p = .accepted b → r64 t .x0 = address p.input (p.start + 2)
  start : ∀ b, path p = .accepted b → r64 t .x8 = BitVec.ofNat 64 p.start
  width : ∀ b, path p = .accepted b → r64 t .x10 = BitVec.ofNat 64 p.lengthOctet
  next : r64 t .x2 = p.next
  magnitude : r64 t .x3 = p.magnitude
  link : r64 t .lr = p.continuation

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

private theorem notZero (a : BitVec 64) :
    (a != 0) = true ↔ a.toNat ≠ 0 := by
  simp [← BitVec.toNat_inj]

private theorem isZero (a : BitVec 64) :
    (a == 0) = true ↔ a.toNat = 0 := by
  simp [← BitVec.toNat_inj]

private theorem wordEqZero {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  rw [← BitVec.toNat_inj, wordNat h]
  rfl

private theorem wordEqOne {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n = 1#64) ↔ n = 1 := by
  rw [← BitVec.toNat_inj, wordNat h]
  rfl

theorem verifyPrefix {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) :
    let p := key (os := os) l g.state
    PrefixResult p g.state (along p.entry (prefixSites (path p)) g.state) := by
  dsimp only
  let s := g.state
  let p := key (os := os) l s
  change PrefixResult p s (along p.entry (prefixSites (path p)) s)
  have pc : s.pc = site p.entry 0 := by simpa [site, address] using h.pc
  have ptr0 : r64 s .x0 = p.input := rfl
  have ptr1 : r64 s .x1 = p.bounds := rfl
  have ptr2 : r64 s .x2 = p.next := rfl
  have ptr3 : r64 s .x3 = p.magnitude := rfl
  have lr : r64 s .lr = p.continuation := h.link
  change s.regs.regs 0#5 = _ at ptr0
  change s.regs.regs 1#5 = _ at ptr1
  change s.regs.regs 2#5 = _ at ptr2
  change s.regs.regs 3#5 = _ at ptr3
  change s.regs.regs 30#5 = _ at lr
  have countBound : p.count < 2^64 := (s.mem.read64 p.bounds).isLt
  have startBound : p.start < 2^64 := (s.mem.read64 (address p.bounds 8)).isLt
  have nextBound : p.nextCapacity < 2^64 := (s.mem.read64 (address p.bounds 16)).isLt
  have magnitudeBound : p.magnitudeCapacity < 2^64 := (s.mem.read64 (address p.bounds 24)).isLt
  have lenBound : p.lengthOctet < 2^64 := Nat.lt_trans (p.octet 1).toNat_lt (by decide)
  have b0 : s.mem.read64 p.bounds = BitVec.ofNat 64 p.count := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat countBound]
    rfl
  have b1 : s.mem.read64 (address p.bounds 8) = BitVec.ofNat 64 p.start := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat startBound]
    rfl
  have b2 : s.mem.read64 (address p.bounds 16) = BitVec.ofNat 64 p.nextCapacity := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat nextBound]
    rfl
  have b3 : s.mem.read64 (address p.bounds 24) = BitVec.ofNat 64 p.magnitudeCapacity := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat magnitudeBound]
    rfl
  have rd0 : s.mem.canRead p.bounds 8 = true := by simpa [address] using h.boundsReadable 0 (by decide)
  have rd1 : s.mem.canRead (address p.bounds 8) 8 = true := h.boundsReadable 1 (by decide)
  have rd2 : s.mem.canRead (address p.bounds 16) 8 = true := h.boundsReadable 2 (by decide)
  have rd3 : s.mem.canRead (address p.bounds 24) 8 = true := h.boundsReadable 3 (by decide)
  have rd (j : Nat) (hj : j < (path p).readCount) :
      s.mem.canRead (address p.input (p.start + j)) 1 = true :=
    h.inputReadable _ (Nat.lt_of_lt_of_le (path_reads p hj) h.geometry.declaredInput)
  have atByte (j : Nat) (hj : j < (path p).readCount) :
      (s.mem.read8 (address p.input (p.start+j))).setWidth 64 =
        BitVec.ofNat 64 (p.octet j).toNat := by
    rw [byteAt l s j (path_reads p hj)]
    exact (BitVec.ofNat_toNat 64 _).symm
  have anOctet (j : Nat) (hj : j < (path p).readCount) :
      (s.mem.read8 (address p.input (p.start + j))).toNat = (p.octet j).toNat :=
    congrArg UInt8.toNat (byteAt l s j (path_reads p hj)).symm
  by_cases nextSmall : p.nextCapacity < 8
  · have chosen : path p = .needNext := by simp [path, nextSmall]
    simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3
    rw [chosen]
    constructor <;>
      simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
        r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
        address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
        rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound,
        nextSmall] <;> try omega
  · by_cases magnitudeSmall : p.magnitudeCapacity < 32
    · have chosen : path p = .needMagnitude := by simp [path, nextSmall, magnitudeSmall]
      simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3
      rw [chosen]
      constructor <;>
        simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
          r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
          RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
          address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
          rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound,
          nextSmall, magnitudeSmall] <;> try omega
    · by_cases badOffset : p.count < p.start
      · have chosen : path p = .offset := by simp [path, nextSmall, magnitudeSmall, badOffset]
        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3
        rw [chosen]
        constructor <;>
          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
            r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
            RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
            rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound,
            nextSmall, magnitudeSmall, badOffset] <;> try omega
      · by_cases short : p.count - p.start < 3
        · have chosen : path p = .short := by simp [path, nextSmall, magnitudeSmall, badOffset, short]
          have ordered : p.start ≤ p.count := by omega
          have restBound : p.count - p.start < 2^64 := by omega
          have roomBound : p.count - p.start - 2 < 2^64 := by omega
          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3
          rw [chosen]
          constructor <;>
            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
              r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
              RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
              rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound,
              ordered, restBound, roomBound, nextSmall, magnitudeSmall, badOffset, short] <;> try omega
        · by_cases badTag : p.octet 0 ≠ 2
          · have chosen : path p = .tag := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag]
            have read0 := rd 0 (by rw [chosen]; decide)
            have oct0 := atByte 0 (by rw [chosen]; decide)
            have nat0 := anOctet 0 (by rw [chosen]; decide)
            have longEnough : 2 ≤ p.count - p.start := by omega
            have ordered : p.start ≤ p.count := by omega
            have restBound : p.count - p.start < 2^64 := by omega
            have roomBound : p.count - p.start - 2 < 2^64 := by omega
            have tagBound : (p.octet 0).toNat < 2^64 := Nat.lt_trans (p.octet 0).toNat_lt (by decide)
            have tagTest : ((p.octet 0).toNat ≠ 2) = (p.octet 0 ≠ 2) := by
              apply congrArg Not
              exact propext ⟨fun h => UInt8.toNat.inj h, fun h => congrArg UInt8.toNat h⟩
            simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat0 oct0 read0
            rw [chosen]
            constructor <;>
              simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0,
                longEnough, ordered, restBound, roomBound, tagBound, tagTest, nextSmall, magnitudeSmall, badOffset, short, badTag] <;> try omega
          · by_cases empty : p.lengthOctet = 0
            · have chosen : path p = .empty := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty]
              have read0 := rd 0 (by rw [chosen]; decide)
              have oct0 := atByte 0 (by rw [chosen]; decide)
              have nat0 := anOctet 0 (by rw [chosen]; decide)
              have read1 := rd 1 (by rw [chosen]; decide)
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
              simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat1 oct1 read1 nat0 oct0 read0
              rw [chosen]
              constructor <;>
                simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                  r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                  RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                  address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                  rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1,
                  longEnough, ordered, restBound, roomBound, tagBound, tagTest, nextSmall, magnitudeSmall, badOffset, short, badTag, empty] <;> try omega
            · by_cases long : 33 < p.lengthOctet
              · have chosen : path p = .long := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long]
                have read0 := rd 0 (by rw [chosen]; decide)
                have oct0 := atByte 0 (by rw [chosen]; decide)
                have nat0 := anOctet 0 (by rw [chosen]; decide)
                have read1 := rd 1 (by rw [chosen]; decide)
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
                simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat1 oct1 read1 nat0 oct0 read0
                rw [chosen]
                constructor <;>
                  simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                    r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                    RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                    address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                    rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1,
                    longEnough, ordered, restBound, roomBound, tagBound, tagTest, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long] <;> try omega
              · by_cases truncated : p.count - p.start - 2 < p.lengthOctet
                · have chosen : path p = .truncated := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated]
                  have read0 := rd 0 (by rw [chosen]; decide)
                  have oct0 := atByte 0 (by rw [chosen]; decide)
                  have nat0 := anOctet 0 (by rw [chosen]; decide)
                  have read1 := rd 1 (by rw [chosen]; decide)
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
                  simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat1 oct1 read1 nat0 oct0 read0
                  rw [chosen]
                  constructor <;>
                    simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                      r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                      RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                      address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                      rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1,
                      longEnough, ordered, restBound, roomBound, tagBound, tagTest, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated] <;> try omega
                · by_cases negative : 128 ≤ (p.octet 2).toNat
                  · have chosen : path p = .negative := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative]
                    have read0 := rd 0 (by rw [chosen]; decide)
                    have oct0 := atByte 0 (by rw [chosen]; decide)
                    have nat0 := anOctet 0 (by rw [chosen]; decide)
                    have read1 := rd 1 (by rw [chosen]; decide)
                    have oct1 := atByte 1 (by rw [chosen]; decide)
                    have nat1 := anOctet 1 (by rw [chosen]; decide)
                    change _ = p.lengthOctet at nat1
                    change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                    have read2 := rd 2 (by rw [chosen]; decide)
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
                    simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                    rw [chosen]
                    constructor <;>
                      simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                        r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                        RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                        address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                        rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2,
                        longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative] <;> try omega
                  · by_cases leading : p.octet 2 = 0
                    · by_cases zero : p.lengthOctet = 1
                      · have room : p.count - p.start - 2 ≠ 0 := by omega
                        have chosen : path p = .zero := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, room]
                        have read0 := rd 0 (by rw [chosen]; decide)
                        have oct0 := atByte 0 (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)
                        have read1 := rd 1 (by rw [chosen]; decide)
                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                        have read2 := rd 2 (by rw [chosen]; decide)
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
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                            r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                            RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                            rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2,
                            room, longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero] <;> try omega
                      · by_cases unnecessary : (p.octet 3).toNat < 128
                        · have chosen : path p = .unnecessary := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary]
                          have read0 := rd 0 (by rw [chosen]; decide)
                          have oct0 := atByte 0 (by rw [chosen]; decide)
                          have nat0 := anOctet 0 (by rw [chosen]; decide)
                          have read1 := rd 1 (by rw [chosen]; decide)
                          have oct1 := atByte 1 (by rw [chosen]; decide)
                          have nat1 := anOctet 1 (by rw [chosen]; decide)
                          change _ = p.lengthOctet at nat1
                          change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                          have read2 := rd 2 (by rw [chosen]; decide)
                          have oct2 := atByte 2 (by rw [chosen]; decide)
                          have nat2 := anOctet 2 (by rw [chosen]; decide)
                          have read3 := rd 3 (by rw [chosen]; decide)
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
                          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat3 oct3 read3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                          rw [chosen]
                          constructor <;>
                            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                              r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                              RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                              rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2, read3, oct3, nat3,
                              longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, secondBound, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary] <;> try omega
                        · have chosen : path p = .accepted true := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary]
                          have read0 := rd 0 (by rw [chosen]; decide)
                          have oct0 := atByte 0 (by rw [chosen]; decide)
                          have nat0 := anOctet 0 (by rw [chosen]; decide)
                          have read1 := rd 1 (by rw [chosen]; decide)
                          have oct1 := atByte 1 (by rw [chosen]; decide)
                          have nat1 := anOctet 1 (by rw [chosen]; decide)
                          change _ = p.lengthOctet at nat1
                          change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                          have read2 := rd 2 (by rw [chosen]; decide)
                          have oct2 := atByte 2 (by rw [chosen]; decide)
                          have nat2 := anOctet 2 (by rw [chosen]; decide)
                          have read3 := rd 3 (by rw [chosen]; decide)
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
                          simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat3 oct3 read3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                          rw [chosen]
                          constructor <;>
                            simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                              r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                              RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                              address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                              rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2, read3, oct3, nat3,
                              longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, secondBound, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary] <;> try omega
                    · by_cases oversized : 32 < p.lengthOctet
                      · have chosen : path p = .oversized := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized]
                        have read0 := rd 0 (by rw [chosen]; decide)
                        have oct0 := atByte 0 (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)
                        have read1 := rd 1 (by rw [chosen]; decide)
                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                        have read2 := rd 2 (by rw [chosen]; decide)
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
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                            r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                            RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                            rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2,
                            longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized] <;> try omega
                      · have chosen : path p = .accepted false := by simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized]
                        have read0 := rd 0 (by rw [chosen]; decide)
                        have oct0 := atByte 0 (by rw [chosen]; decide)
                        have nat0 := anOctet 0 (by rw [chosen]; decide)
                        have read1 := rd 1 (by rw [chosen]; decide)
                        have oct1 := atByte 1 (by rw [chosen]; decide)
                        have nat1 := anOctet 1 (by rw [chosen]; decide)
                        change _ = p.lengthOctet at nat1
                        change _ = BitVec.ofNat 64 p.lengthOctet at oct1
                        have read2 := rd 2 (by rw [chosen]; decide)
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
                        simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd0 rd1 rd2 rd3 b1 b2 b3 nat2 oct2 read2 nat1 oct1 read1 nat0 oct0 read0
                        rw [chosen]
                        constructor <;>
                          simp [chosen, prefixSites, Plan, along, StopPC, scalar, observation, allowed, prefixEvent,
                            r64, State.setPC, State.setPState, State.setMem, State.writeReg64, State.readReg64,
                            RegFile.read, RegFile.write, use, readAt, writeAt, event, pc, ptr0, ptr1, ptr2, ptr3, lr,
                            address, BitVec.ofNat_add, BitVec.add_assoc, wordNat, wordSub, Nat.mod_eq_of_lt, isZero, notZero, wordEqZero, wordEqOne, b0, b1, b2, b3,
                            rd0, rd1, rd2, rd3, countBound, startBound, nextBound, magnitudeBound, lenBound, read0, oct0, nat0, read1, oct1, nat1, read2, oct2, nat2,
                            longEnough, ordered, restBound, roomBound, tagBound, tagTest, leadBound, nonzeroLead, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized] <;> try omega

end Quic.DerIntGet.ARM64
