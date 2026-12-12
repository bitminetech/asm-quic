import Std.Tactic.BVDecide
import Proofs.QuicDerTakeX86_64Walk
import Proofs.QuicDerTakeX86_64Arithmetic

set_option maxHeartbeats 40000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 80

namespace Quic.DerTake.X86_64
open X86
open Quic.DerNext (Content byte lengthField)
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

private def specMemory (p : Public) (m : Mem) : Mem :=
  match (results p).2 with
  | none => m
  | some (tag, start, stop) =>
    ((m.writeSize .q p.output tag).writeSize .q (address p.output 8) start).writeSize .q (address p.output 16) stop

private def along (base : Address) (s : Cpu) (rows : List (Nat × Location)) : Cpu :=
  rows.foldl (fun s row => scalar base s (index row)) s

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

private theorem modelPlan (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    let p := key (os := os) l s
    let rows := traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)
    let t := along p.entry s rows
    Plan p.entry p rows s t ∧ t.rip = callReturn l ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = (results p).1 ∧ t.mem = specMemory p s.mem := by
  let p := key (os := os) l s
  let n := extent s
  let x := fun j => s.mem.read (address s.regs.rdi j)
  let bytes : ByteArray := ⟨p.bytes.toArray⟩
  have size : bytes.size = n.toNat := by
    simp [bytes, p, key, ByteArray.size, slice_length, n]
  have get (j : Nat) (hj : j < n.toNat) : byte bytes j = UInt8.ofBitVec (x j) :=
    slice_get _ _ _ _ hj
  change Plan l.actualEntry p (traceSites (route bytes p.expectedTag)) s
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))) ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).rip = callReturn l ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).ms = none ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).regs.rsp = s.regs.rsp + 8 ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).regs.rax = (results p).1 ∧
    (along l.actualEntry s (traceSites (route bytes p.expectedTag))).mem = specMemory p s.mem
  let wanted := s.mem.readSize .q s.regs.rsi
  have tagNat : p.expectedTag.toNat = wanted.toNat := rfl
  have specTag : s.mem.readSize .q s.regs.rsi = wanted := rfl
  have routeOutput (value : Option Content) (r : DerNext.bounded bytes = value) :
      results p = outcomeOf (value.bind fun c => if c.tag.toNat = wanted.toNat then some c else none) := by
    rw [resultEq]
    change outcomeOf (DerNext.bounded bytes >>= _) = _
    rw [r]
    rfl
  have nEq : s.mem.readSize .q s.regs.rdx = n := rfl
  have pc := h.pc
  have live := h.live
  have ret := h.returnWord
  have canonicalRet := h.canonical
  have byteZero (a : BitVec 8) : UInt8.ofBitVec a = 0 ↔ a.toNat = 0 := by
    rw [← UInt8.toNat_inj]
    rfl
  have read0 : s.mem.read s.regs.rdi = x 0 := by simp [x, address]
  have read1 : s.mem.read (s.regs.rdi + 1#64) = x 1 := rfl
  have read2 : s.mem.read (s.regs.rdi + 2#64) = x 2 := rfl
  have read3 : s.mem.read (s.regs.rdi + 3#64) = x 3 := rfl
  have byteMod (a : BitVec 8) : a.toNat % 18446744073709551616 = a.toNat := by
    exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have preserveStack (m : Mem) (k : Nat) (hk : k + 8 ≤ 24) (v : Address) :
      (m.writeSize .q (address s.regs.rcx k) v).readSize .q s.regs.rsp =
        m.readSize .q s.regs.rsp := by
    apply wordOther
    intro j hj i hi eq
    have stack := address_inside p.stack os.profile.stack j h.geometry.stackValid (by omega)
    have pattern := address_inside p.output 24 (k+i) h.geometry.outputValid (by omega)
    have atOutput : address p.output (k+i) = address (address s.regs.rcx k) i := by
      simp [p, key, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [atOutput, ← eq] at pattern
    exact h.geometry.separatedStack _ pattern stack
  have addr0 (m : Mem) (v : Address) : (m.writeSize .q s.regs.rcx v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa [address] using preserveStack m 0 (by decide) v
  have addr8 (m : Mem) (v : Address) : (m.writeSize .q (s.regs.rcx + 8#64) v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa only [address] using preserveStack m 8 (by decide) v
  have addr16 (m : Mem) (v : Address) : (m.writeSize .q (s.regs.rcx + 16#64) v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa only [address] using preserveStack m 16 (by decide) v
  by_cases small : n.toNat < 2
  · have routeEq : route bytes p.expectedTag = .emptyHeader := by simp [route, size, small]
    have res : DerNext.bounded bytes = none := by simp [DerNext.bounded, size, small]
    have result := routeOutput none res
    rw [routeEq]
    simp only [specMemory, result, outcomeOf]
    simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
    simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
      address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
      p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
      nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
      byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small]
    <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
        testByte, byteDword, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
        branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small]
  · have get0 := get 0 (by omega)
    have get1 := get 1 (by omega)
    by_cases zero : (x 0).toNat = 0
    · have routeEq : route bytes p.expectedTag = .zeroTag := by simp [route, small, zero, size, signedByte, byteZero, get0, get1]
      have res : DerNext.bounded bytes = none := by
        simp [DerNext.bounded, lengthField, small, zero, size, signedByte, byteZero, get0, get1]
      have result := routeOutput _ res
      rw [routeEq]
      simp only [specMemory, result, outcomeOf]
      simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
      simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
        address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
        p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
        nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
        byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero]
      <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
          testByte, byteDword, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
          branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero]
    · by_cases high : (x 0).toNat % 32 = 31
      · have routeEq : route bytes p.expectedTag = .highTag := by simp [route, small, zero, high, size, signedByte, byteZero, get0, get1]
        have res : DerNext.bounded bytes = none := by
          simp [DerNext.bounded, lengthField, small, zero, high, size, signedByte, byteZero, get0, get1]
        have result := routeOutput _ res
        rw [routeEq]
        simp only [specMemory, result, outcomeOf]
        simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
        simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
          address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
          p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
          nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
          byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high]
        <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
            testByte, byteDword, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
            branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high]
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
          simp only [specMemory, reject, Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
          simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
            address, observedAt, event, readAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
            p, key, atPC, reg, write, byteWord, cmp, logical, branch, returned,
            nEq, specTag, ret, live, canonicalRet, read0, byteMod, small, zero, high]
          <;> simp [compareTag, compareTagMask, compareBelow, compareExpectedTag, matchesTag,
            testByte, byteDword, byteMod, branch, atPC, write, dword, logical, Cpu.undefBit, ret,
            small, zero, high]
        · by_cases short : (x 1).toNat < 128
          · by_cases shortfit : n.toNat < 2 + (x 1).toNat
            · have routeEq : route bytes p.expectedTag = .short false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have res : DerNext.bounded bytes = none := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have result := routeOutput _ res
              rw [routeEq]
              simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
              simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
              simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, shortfit]
              <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                  testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                  branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, shortfit]
            · have routeEq : route bytes p.expectedTag = .short true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 2, 2 + (x 1).toNat⟩ := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have result := routeOutput _ res
              rw [routeEq]
              simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
              simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
              simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, shortfit]
              <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                  testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                  branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, shortfit]
          · by_cases one : (x 1).toNat = 129
            · by_cases littleOne : n.toNat < 3
              · have routeEq : route bytes p.expectedTag = .missingOne := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1] <;> omega
                have result := routeOutput _ res
                rw [routeEq]
                simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                  address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                  p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                  nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                  byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, littleOne]
                <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                    testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                    branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, littleOne]
              · have get2 := get 2 (by omega)
                by_cases notMinimal : (x 2).toNat < 128
                · have routeEq : route bytes p.expectedTag = .nonminimalOne := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2] <;> omega
                  have result := routeOutput _ res
                  rw [routeEq]
                  simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                  simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                  simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                    address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                    p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                    nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                    byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, littleOne, notMinimal]
                  <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                      testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                      branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, littleOne, notMinimal]
                · by_cases onefit : n.toNat < 3 + (x 2).toNat
                  · have routeEq : route bytes p.expectedTag = .longOne false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                    simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                      address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                      p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                      nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                      byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, littleOne, notMinimal, onefit]
                    <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                        testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                        branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, littleOne, notMinimal, onefit]
                  · have enough : 3 ≤ n.toNat := by omega
                    have minimal : 128 ≤ (x 2).toNat := by omega
                    have routeEq : route bytes p.expectedTag = .longOne true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit]
                    have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 3, 3 + (x 2).toNat⟩ := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                    simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                      address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                      p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                      nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                      byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, littleOne, notMinimal, onefit]
                    <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                        testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                        branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, littleOne, notMinimal, onefit]
            · by_cases two : (x 1).toNat = 130
              · by_cases littleTwo : n.toNat < 4
                · have routeEq : route bytes p.expectedTag = .missingTwo := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1] <;> omega
                  have result := routeOutput _ res
                  rw [routeEq]
                  simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                  simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                  simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                    address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                    p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                    nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                    byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, two, littleTwo]
                  <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                      testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                      branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, two, littleTwo]
                · have get2 := get 2 (by omega)
                  have get3 := get 3 (by omega)
                  by_cases leading : (x 2).toNat = 0
                  · have routeEq : route bytes p.expectedTag = .leadingZero := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3] <;> omega
                    have result := routeOutput _ res
                    rw [routeEq]
                    simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                    simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                    simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                      address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                      p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                      nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                      byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, two, littleTwo, leading]
                    <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                        testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                        branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, two, littleTwo, leading]
                  · by_cases twofit : n.toNat < 4 + (256 * (x 2).toNat + (x 3).toNat)
                    · have routeEq : route bytes p.expectedTag = .longTwo false := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit]
                      have res : DerNext.bounded bytes = none := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit] <;> omega
                      have result := routeOutput _ res
                      rw [routeEq]
                      simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                      simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                      simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                        address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                        p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                        nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                        byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, two, littleTwo, leading, twofit]
                      <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                          testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                          branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, two, littleTwo, leading, twofit]
                    · have enough : 4 ≤ n.toNat := by omega
                      have minimal : 0 < (x 2).toNat := by omega
                      have routeEq : route bytes p.expectedTag = .longTwo true := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit]
                      have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 4, 4 + (256 * (x 2).toNat + (x 3).toNat)⟩ := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit] <;> omega
                      have result := routeOutput _ res
                      rw [routeEq]
                      simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                      simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                      simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                        address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                        p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                        nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                        byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, two, littleTwo, leading, twofit]
                      <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                          testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                          branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, two, littleTwo, leading, twofit]
              · have routeEq : route bytes p.expectedTag = .badLength := by simp [route, tagNat, ← matchesTag, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have result := routeOutput _ res
                rw [routeEq]
                simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag]
                simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
                simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                  address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                  p, key, atPC, reg, write, byteWord, cmp, logical, shiftLength, branch, store, returned,
                  nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                  byteMod, sum2, sum3, sumLong, sum4, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte, signedByte, small, zero, high, short, one, two]
                <;> try simp [compareTag, compareTagMask, compareBelowByte, compareOne, compareTwo, compareBelow, compareAbove,
                    testByte, byteDword, compareExpectedTag, specTag, ← matchesTag, shiftedByte, packedLength, byteMod, sum2, sum3, sumLong, sum4,
                    branch, atPC, write, dword, logical, Cpu.undefBit, ret, addr0, addr8, addr16, small, zero, high, short, one, two]

private theorem outputOfSpec (p : Public) (m : Mem) (g : (region p.output 24).Valid) :
    let written := specMemory p m
    (match (results p).2 with
      | some (tag, start, stop) => written.readSize .q p.output = tag ∧
          written.readSize .q (address p.output 8) = start ∧
          written.readSize .q (address p.output 16) = stop
      | none => written.read = m.read) ∧
    (∀ a, ¬ (region p.output 24).Contains a → written.read a = m.read a) ∧
    True := by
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
      (hq : ¬ (region p.output 24).Contains q) (m : Mem) (v : BitVec 64) :
      (m.writeSize .q (address p.output off) v).read q = m.read q := by
    apply memoryOther
    intro i hi e
    change i < 8 at hi
    rw [sum] at e
    exact hq (e ▸ address_inside _ _ _ g (by omega))
  cases out : (results p).2 with
  | none => simp [specMemory, out]
  | some w =>
    rcases w with ⟨tag, start, stop⟩
    simp only [specMemory, out]
    refine ⟨⟨?_, ?_, roundtrip_readSize_writeSize_q _ _ _⟩, ?_, True.intro⟩
    · have one := separate 0 8 (by decide) (by decide) (by decide)
      have two := separate 0 16 (by decide) (by decide) (by decide)
      simp [address] at one two
      rw [wordOther _ _ _ _ (by simpa [address] using two),
        wordOther _ _ _ _ (by simpa [address] using one), roundtrip_readSize_writeSize_q]
    · rw [wordOther _ _ _ _ (separate 8 16 (by decide) (by decide) (by decide)), roundtrip_readSize_writeSize_q]
    · intro q hq
      rw [stable 0 16 (by decide) q hq, stable 0 8 (by decide) q hq]
      simpa [address] using stable 0 0 (by decide) q hq m tag

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = (results (key (os := os) l s)).1 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem := by
  let p := key (os := os) l s
  let rows := traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)
  let t := along p.entry s rows
  obtain ⟨plan, ret, live, sp, status, mem⟩ := modelPlan os l s h
  have valid : SitesValid rows := routeSitesValid _
  have extent : imageExtent os.profile = 176 := by cases os <;> rfl
  obtain ⟨run, frame⟩ := planExec os p h.geometry rows s t valid plan h.codeCanonical h.image
  refine ⟨t, ⟨run, ret, ?_⟩, status, live, sp, frame, mem⟩
  intro e member eq
  apply h.returnOutside
  rw [← eq, ← extent]
  exact (traceSafe os p h.geometry e member).1

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : Cpu) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      t.regs.rax = (results (key (os := os) l s)).1 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, sp, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, sp, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.2.1
    have outcome := outputOfSpec p s.mem h.geometry.outputValid
    rw [← mem] at outcome
    exact outcome
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have status := result l s t _ h run
    exact ⟨run.2.1, status.2.1, status.2.2.1, status.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 48
      unfold trace
      rw [List.length_map]
      cases route ⟨p.bytes.toArray⟩ p.expectedTag
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.DerTake.X86_64
