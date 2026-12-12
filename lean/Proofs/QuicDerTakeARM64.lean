import Std.Tactic.BVDecide
import Proofs.QuicDerTakeARM64Walk
import Proofs.QuicDerTakeARM64Arithmetic

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 80

namespace Quic.DerTake.ARM64
open Arm64
open Quic.DerNext (Content byte lengthField)
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

private def specMemory (p : Public) (m : Memory) : Memory :=
  match (results p).2 with
  | none => m
  | some (tag, start, stop) =>
    ((m.write64 p.output tag).write64 (address p.output 8) start).write64 (address p.output 16) stop

private def along (base : Address) (s : State) (rows : List (Nat × Location)) : State :=
  rows.foldl (fun s row => scalar base s (row.1 / 4)) s

private theorem signedByte (a : BitVec 8) : (UInt8.ofBitVec a).toNat = a.toNat := rfl

private theorem sum2 (a : BitVec 8) : (2 + a.toNat) % 18446744073709551616 = 2 + a.toNat :=
  Nat.mod_eq_of_lt (by have := a.isLt; omega)

private theorem sum3 (a : BitVec 8) : (3 + a.toNat) % 18446744073709551616 = 3 + a.toNat :=
  Nat.mod_eq_of_lt (by have := a.isLt; omega)

private theorem sumLong (a b : BitVec 8) :
    (4 + (256 * a.toNat + b.toNat) % 18446744073709551616) % 18446744073709551616 =
      4 + (256 * a.toNat + b.toNat) := by
  have := a.isLt
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem sum4 (a b : BitVec 8) :
    (4 + (256 * a.toNat + b.toNat)) % 18446744073709551616 =
      4 + (256 * a.toNat + b.toNat) :=
  Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)

private theorem wordOfByte (a : BitVec 8) : BitVec.ofNat 64 a.toNat = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem byteEqZero (a : BitVec 8) : a.setWidth 32 = 0#32 ↔ a.toNat = 0 := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2^32)]

private theorem wordNat (a : BitVec 8) : (a.setWidth 32).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  have h := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

private def outcomeOf (value : Option Content) :
    BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match value with
  | none => (2, none)
  | some content => (0, some (BitVec.ofNat 64 content.tag.toNat,
      BitVec.ofNat 64 content.start, BitVec.ofNat 64 content.stop))

private theorem resultEq (p : Public) :
    results p = outcomeOf (bounded ⟨p.bytes.toArray⟩ p.expectedTag) := by
  unfold results outcome outcomeOf
  rw [reference_correct]
  rfl

private theorem writePerm (m : Memory) (a b : Address) (v : BitVec 64) :
    (m.write64 a v).canWrite b 8 = m.canWrite b 8 := by
  simp only [Memory.canWrite, Memory.allPerm, permWrite]

private theorem modelPlan (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    let p := key (os := os) l s
    let rows := traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)
    let t := along p.entry s rows
    Plan p.entry p rows s t ∧ t.pc = callReturn l ∧
      input t = (results p).1 ∧ t.mem = specMemory p s.mem := by
  let p := key (os := os) l s
  let rows := traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)
  let t := along p.entry s rows
  let n := s.mem.read64 (count s)
  let x := fun j => s.mem.read8 (address (input s) j)
  let bytes : ByteArray := ⟨p.bytes.toArray⟩
  change Plan l.actualEntry p rows s t ∧ t.pc = callReturn l ∧
    input t = (results p).1 ∧ t.mem = specMemory p s.mem
  have size : bytes.size = n.toNat := by
    simp [bytes, p, key, ByteArray.size, slice_length, n]
  have get (j : Nat) (hj : j < n.toNat) : byte bytes j = UInt8.ofBitVec (x j) :=
    slice_get _ _ _ _ hj
  have read (j : Nat) (hj : j < n.toNat) :
      s.mem.canRead (address (input s) j) 1 = true := h.spanReadable j hj
  have wr0 := h.outputWritable 0 (by decide)
  have wr1 := h.outputWritable 1 (by decide)
  have wr2 := h.outputWritable 2 (by decide)
  have countRead := h.countReadable
  have pc := h.pc
  have lr := h.link
  change Plan l.actualEntry p (traceSites (route bytes p.expectedTag)) s
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))) ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).pc = callReturn l ∧
    input (along l.actualEntry s (traceSites (route bytes p.expectedTag))) = (results p).1 ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).mem = specMemory p s.mem
  let wanted := s.mem.read64 (tag s)
  have tagNat : p.expectedTag.toNat = wanted.toNat := rfl
  have tagRead := h.tagReadable
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at tagRead
  have specTag : s.mem.read64 (s.regs.regs 1#5) = wanted := rfl
  have routeOutput (value : Option Content) (r : DerNext.bounded bytes = value) :
      results p = outcomeOf (value.bind fun c => if c.tag.toNat = wanted.toNat then some c else none) := by
    rw [resultEq]
    change outcomeOf (DerNext.bounded bytes >>= _) = _
    rw [r]
    rfl
  have nEq : s.mem.read64 (s.regs.regs 2#5) = n := rfl
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at countRead
  change s.regs.regs 30#5 = callReturn l at lr
  have byteZero (a : BitVec 8) : UInt8.ofBitVec a = 0 ↔ a.toNat = 0 := by
    rw [← UInt8.toNat_inj]
    rfl
  have decode0 : s.mem.read8 (s.regs.regs 0#5) = x 0 := by simp [x, address, input, State.readReg64, RegFile.read]
  have decode1 : s.mem.read8 (s.regs.regs 0#5 + 1#64) = x 1 := rfl
  have decode2 : s.mem.read8 (s.regs.regs 0#5 + 2#64) = x 2 := rfl
  have decode3 : s.mem.read8 (s.regs.regs 0#5 + 3#64) = x 3 := rfl
  have tagMask (a : BitVec 8) : a.toNat &&& 31 = a.toNat % 32 := by
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have wr0' : s.mem.canWrite (s.regs.regs 3#5) 8 = true := by
    simpa [output, State.readReg64, RegFile.read, address] using wr0
  have wr1' : s.mem.canWrite (s.regs.regs 3#5 + 8#64) 8 = true := wr1
  have wr2' : s.mem.canWrite (s.regs.regs 3#5 + 16#64) 8 = true := wr2
  have byteMod32 (a : BitVec 8) : a.toNat % 4294967296 = a.toNat := by
    have h := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have byteMod64 (a : BitVec 8) : a.toNat % 18446744073709551616 = a.toNat := by
    have h := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  by_cases small : n.toNat < 2
  · have routeEq : route bytes p.expectedTag = .emptyHeader := by simp [route, size, small]
    have res : DerNext.bounded bytes = none := by simp [DerNext.bounded, size, small]
    have result := routeOutput none res
    rw [routeEq]
    simp only [specMemory, result, outcomeOf]
    simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
      site, address, observedAt, event, readAt, instructions, p, key, count, input,
      r64, use, State.setPC, State.writeReg64, State.setPState, State.readReg64,
      RegFile.read, RegFile.write, nEq, small, lr, evalAddrMode]
  · have get0 := get 0 (by omega)
    have get1 := get 1 (by omega)
    have rd0 : s.mem.canRead (s.regs.regs 0#5) 1 = true := by simpa [input, State.readReg64, RegFile.read, address] using read 0 (by omega)
    have rd1 : s.mem.canRead (s.regs.regs 0#5 + 1#64) 1 = true := read 1 (by omega)
    by_cases zero : (x 0).toNat = 0
    · have routeEq : route bytes p.expectedTag = .zeroTag := by simp [route, small, zero, size, signedByte, byteZero, get0, get1]
      have res : DerNext.bounded bytes = none := by
        simp [DerNext.bounded, lengthField, small, zero, size, signedByte, byteZero, get0, get1]
      have result := routeOutput _ res
      rw [routeEq]
      simp only [specMemory, result, outcomeOf]
      simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
        site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
        r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
        State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
        decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
        BitVec.setWidth_setWidth_of_le, wordOfByte, small, zero, rd0, rd1]
    · by_cases high : (x 0).toNat % 32 = 31
      · have routeEq : route bytes p.expectedTag = .highTag := by simp [route, small, zero, high, size, signedByte, byteZero, get0, get1]
        have res : DerNext.bounded bytes = none := by
          simp [DerNext.bounded, lengthField, small, zero, high, size, signedByte, byteZero, get0, get1]
        have result := routeOutput _ res
        rw [routeEq]
        simp only [specMemory, result, outcomeOf]
        simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
          site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
          r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
          State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
          decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
          BitVec.setWidth_setWidth_of_le, wordOfByte, small, zero, high, rd0, rd1]
      · by_cases matchesTag : (x 0).toNat = wanted.toNat
        rotate_left
        · have routeEq : route bytes p.expectedTag = .tagMismatch := by
            simp [route, size, small, zero, high, get0, byteZero, signedByte, tagNat, matchesTag]
          have reject : results p = (2, none) := by
            rw [resultEq, bounded_reject_tag]
            rfl
            change (byte bytes 0).toNat ≠ wanted.toNat
            simpa only [get0, signedByte] using matchesTag
          rw [routeEq]
          simp only [specMemory, reject]
          simp [Plan, along, traceSites, scalar, allowed, countRead, tagRead, observe, pc,
            site, address, observedAt, event, readAt, instructions, p, key, count, input, tag,
            r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.readReg64,
            State.readReg32, RegFile.read, RegFile.write, nEq, specTag, small, zero, high, lr,
            evalAddrMode, decode0, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64,
            matchesTag, rd0]
        · by_cases short : (x 1).toNat < 128
          · by_cases shortfit : n.toNat < 2 + (x 1).toNat
            · have routeEq : route bytes p.expectedTag = .short false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have res : DerNext.bounded bytes = none := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have result := routeOutput _ res
              rw [routeEq]
              simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
              simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, shortfit, rd0, rd1]
            · have routeEq : route bytes p.expectedTag = .short true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 2, 2 + (x 1).toNat⟩ := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have result := routeOutput _ res
              rw [routeEq]
              simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
              simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, shortfit, rd0, rd1]
          · by_cases one : (x 1).toNat = 129
            · by_cases littleOne : n.toNat < 3
              · have routeEq : route bytes p.expectedTag = .missingOne := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1] <;> omega
                have result := routeOutput _ res
                rw [routeEq]
                simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                  site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                  r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                  State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                  decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                  BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, littleOne, rd0, rd1]
              · have get2 := get 2 (by omega)
                have rd2 : s.mem.canRead (s.regs.regs 0#5 + 2#64) 1 = true := read 2 (by omega)
                by_cases notMinimal : (x 2).toNat < 128
                · have routeEq : route bytes p.expectedTag = .nonminimalOne := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2] <;> omega
                  have result := routeOutput _ res
                  rw [routeEq]
                  simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                  simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                    site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                    r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                    State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                    decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                    BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, rd0, rd1, rd2]
                · by_cases onefit : n.toNat < 3 + (x 2).toNat
                  · have routeEq : route bytes p.expectedTag = .longOne false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                      site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                      r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                      State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                      decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                      BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, rd0, rd1, rd2]
                  · have enough : 3 ≤ n.toNat := by omega
                    have minimal : 128 ≤ (x 2).toNat := by omega
                    have routeEq : route bytes p.expectedTag = .longOne true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit]
                    have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 3, 3 + (x 2).toNat⟩ := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                      site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                      r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                      State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                      decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                      BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, rd0, rd1, rd2]
            · by_cases two : (x 1).toNat = 130
              · by_cases littleTwo : n.toNat < 4
                · have routeEq : route bytes p.expectedTag = .missingTwo := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1] <;> omega
                  have result := routeOutput _ res
                  rw [routeEq]
                  simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                  simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                    site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                    r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                    State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                    decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                    BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, two, littleTwo, rd0, rd1]
                · have get2 := get 2 (by omega)
                  have rd2 : s.mem.canRead (s.regs.regs 0#5 + 2#64) 1 = true := read 2 (by omega)
                  have get3 := get 3 (by omega)
                  have rd3 : s.mem.canRead (s.regs.regs 0#5 + 3#64) 1 = true := read 3 (by omega)
                  by_cases leading : (x 2).toNat = 0
                  · have routeEq : route bytes p.expectedTag = .leadingZero := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                      site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                      r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                      State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                      decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                      BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, rd0, rd1, rd2, rd3]
                  · by_cases twofit : n.toNat < 4 + (256 * (x 2).toNat + (x 3).toNat)
                    · have routeEq : route bytes p.expectedTag = .longTwo false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit]
                      have res : DerNext.bounded bytes = none := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit] <;> omega
                      have result := routeOutput _ res
                      rw [routeEq]
                      simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                      simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                        site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                        r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                        State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                        decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                        BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, rd0, rd1, rd2, rd3]
                    · have enough : 4 ≤ n.toNat := by omega
                      have minimal : 0 < (x 2).toNat := by omega
                      have routeEq : route bytes p.expectedTag = .longTwo true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit]
                      have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 4, 4 + (256 * (x 2).toNat + (x 3).toNat)⟩ := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit] <;> omega
                      have result := routeOutput _ res
                      rw [routeEq]
                      simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                      simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                        site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                        r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                        State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                        decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                        BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, rd0, rd1, rd2, rd3]
                      <;> simp [sum4, twofit, writePerm, wr0', wr1', wr2']
              · have routeEq : route bytes p.expectedTag = .badLength := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have result := routeOutput _ res
                rw [routeEq]
                simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                simp [Plan, along, traceSites, scalar, allowed, countRead, observe, pc,
                  site, address, observedAt, event, readAt, writeAt, instructions, p, key, count, input, output,
                  r64, r32, use, State.setPC, State.writeReg64, State.setPState, State.setMem,
                  State.readReg64, State.readReg32, RegFile.read, RegFile.write, nEq, lr, evalAddrMode,
                  decode0, decode1, decode2, decode3, byteEqZero, wordNat, maskTag, tagMask, byteMod32, byteMod64, longLength, -BitVec.setWidth_or, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, signedByte, writePerm, wr0', wr1', wr2',
                  BitVec.setWidth_setWidth_of_le, wordOfByte, tagRead, tag, specTag, byteMod64, ← matchesTag, small, zero, high, short, one, two, rd0, rd1]

private theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : State} {events other : List Access}
    (one : Executes base events s t)
    (two : Executes base other s u)
    (onePC : t.pc = ret) (twoPC : u.pc = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩

private theorem storeRead (m : Memory) (p : Address) (v : BitVec 64) :
    (m.write64 p v).read64 p = v := by
  have atByte {m : Memory} {p : Address} {v : BitVec 8} :
      (m.write8 p v).read8 p = v := by
    simp [Memory.write8, Memory.read8]
  have other {m : Memory} {p a : Address} {v : BitVec 8} (apart : a ≠ p) :
      (m.write8 p v).read8 a = m.read8 a := by
    simp [Memory.write8, Memory.read8, apart]
  have apart (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro a
    exact h (by bv_omega)
  simp only [Memory.read64, Memory.write64]
  repeat first
    | rw [atByte]
    | rw [other (apart _ _ (by decide))]
  bv_normalize



private theorem wordOther (m : Memory) (a b v : Address)
    (apart : ∀ i < 8, ∀ j < 8, address a i ≠ address b j) :
    (m.write64 b v).read64 a = m.read64 a := by
  have byte (i : Nat) (hi : i < 8) :
      (m.write64 b v).read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) := by
    unfold Memory.read8
    exact congrArg (fun v => match v with | some (_, b) => b | none => 0#8) (storeOther _ _ _ _
      (fun j hj => apart i hi j hj))
  simp only [Memory.read64, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
    byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

private theorem outputOfSpec (p : Public) (m : Memory) (g : (region p.output 24).Valid) :
    let written := specMemory p m
    (match (results p).2 with
      | some (tag, start, stop) => written.read64 p.output = tag ∧
          written.read64 (address p.output 8) = start ∧
          written.read64 (address p.output 16) = stop
      | none => written.read8 = m.read8) ∧
    (∀ a, ¬ (region p.output 24).Contains a → written.read8 a = m.read8 a) ∧
    (∀ a, written.perm a = m.perm a) := by
  have sum (a b : Nat) : address (address p.output a) b = address p.output (a+b) := by
    simp [address, BitVec.ofNat_add, BitVec.add_assoc]
  have separate (a b : Nat) (ha : a + 8 ≤ 24) (hb : b + 8 ≤ 24)
      (gap : a + 8 ≤ b ∨ b + 8 ≤ a) :
      ∀ i < 8, ∀ j < 8, address (address p.output a) i ≠ address (address p.output b) j := by
    intro i hi j hj eq
    rw [sum, sum] at eq
    have e := congrArg BitVec.toNat eq
    rw [address_nat_inside _ _ _ g (by omega : a+i < 24),
      address_nat_inside _ _ _ g (by omega : b+j < 24)] at e
    omega
  have stable (a off : Nat) (h : off + 8 ≤ 24) (q : Address)
      (hq : ¬ (region p.output 24).Contains q) (m : Memory) (v : BitVec 64) :
      (m.write64 (address p.output off) v).read8 q = m.read8 q := by
    unfold Memory.read8
    rw [storeOther]
    intro i hi e
    rw [sum] at e
    exact hq (e ▸ address_inside _ _ _ g (by omega))
  cases out : (results p).2 with
  | none => simp [specMemory, out]
  | some w =>
    rcases w with ⟨tag, start, stop⟩
    simp only [specMemory, out]
    refine ⟨⟨?_, ?_, storeRead _ _ _⟩, ?_, fun q => by simp only [permWrite]⟩
    · have one := separate 0 8 (by decide) (by decide) (by decide)
      have two := separate 0 16 (by decide) (by decide) (by decide)
      simp [address] at one two
      rw [wordOther _ _ _ _ (by simpa [address] using two),
        wordOther _ _ _ _ (by simpa [address] using one), storeRead]
    · rw [wordOther _ _ _ _ (separate 8 16 (by decide) (by decide) (by decide)), storeRead]
    · intro q hq
      rw [stable 0 16 (by decide) q hq, stable 0 8 (by decide) q hq]
      simpa [address] using stable 0 0 (by decide) q hq m tag

private theorem modelExec (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      input t = (results (key (os := os) l s)).1 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem := by
  let p := key (os := os) l s
  let rows := traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)
  let t := along p.entry s rows
  obtain ⟨plan, ret, status, mem⟩ := modelPlan os l s h
  have valid : sitesValid rows := routeSitesValid _
  have frame := planFrame p.entry p rows s t valid plan
  have running := congrArg State.status frame.2
  have extent : imageExtent os.profile = 180 := by cases os <;> rfl
  have run := planExec os.profile p.entry p h.geometry rfl extent rows valid s t plan
    h.live h.image
  refine ⟨t, ⟨run, ret, ?_⟩, status, running.trans h.live, frame, mem⟩
  intro e member eq
  apply h.returnOutside
  rw [← eq, ← extent]
  exact (traceSafe os p h.geometry e member).1

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : State) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      input t = (results (key (os := os) l s)).1 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.1
    have outcome := outputOfSpec p s.mem h.geometry.outputValid
    rw [← mem] at outcome
    exact outcome
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have status := result l s t _ h run
    exact ⟨run.2.1, status.2.1, status.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 45
      unfold trace
      rw [List.length_map]
      cases route ⟨p.bytes.toArray⟩ p.expectedTag
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.DerTake.ARM64
