import Proofs.QuicDetectLossARM64Calls
import Proofs.QuicRecordAtARM64
import Proofs.QuicDetectLossARM64SavedFrame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

private theorem record_fetch_execution (base leafBase : Word) (n : Nat) (s t : State)
    (run : Quic.RecordAt.ARM64.CountedSteps (Quic.RecordAt.ARM64.program leafBase) n s t)
    (tLive : t.status = .Running) :
    ∃ events, Fetched (program base) s events t ∧
      (events.filter (fun event => match event with | .fetch .. => true | _ => false)).length = n := by
  induction run with
  | zero s => exact ⟨[], .done _, rfl⟩
  | next step tail ih =>
    cases step with
    | exec live fetched =>
      obtain ⟨events, suffix, count⟩ := ih tLive
      exact ⟨_, .next live fetched suffix, by simp [observe, List.filter_append, count]; split <;> simp <;> omega⟩
    | halt_unmapped =>
      cases tail with
      | zero => simp at tLive
      | next stopped _ => cases stopped <;> contradiction
    | extern _ hook _ _ => change none = some _ at hook; contradiction
    | extern_fault _ hook _ => change none = some _ at hook; contradiction

/-- The checked record-index leaf executes at the detector's linked target.
The exact post-call memory contains the reference ring offset, and its
twelve fetched instructions use the same program semantics as the caller. -/
theorem record_at_leaf (base : Word) (s : State)
    (ready : Quic.RecordAt.ARM64.EqualEntry (instructionAddress base 63 - 2508) s) :
    let offset := Quic.RecordAt.ARM64.referenceValue s
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      (events.filter (fun event => match event with | .fetch .. => true | _ => false)).length = 12 ∧
      t.pc = value s 30#5 ∧ t.mem = s.mem.write64 (value s 2#5) offset ∧
      t.sp = s.sp ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → value t r = value s r := by
  let leaf := instructionAddress base 63 - 2508
  let t := Quic.RecordAt.ARM64.executeDecoded leaf s
  obtain ⟨status, ret, sp, live, regs, _⟩ := Quic.RecordAt.ARM64.callGuarantee leaf s ready
  have mem := (Quic.RecordAt.ARM64.exactEffect leaf s ready).1
  have fetched := Quic.RecordAt.ARM64.fetchedSteps leaf s ready
  obtain ⟨events, run, count⟩ := record_fetch_execution base leaf 12 s t fetched live
  refine ⟨t, events, run, count, ret, mem, sp, live, status, ?_⟩
  intro r h0 h3 h4
  simp only [value, State.readReg64]
  rw [show t.regs.read r = s.regs.read r from regs r h0 h3 h4]

private abbrev region := Quic.Baseline.Region.mk

/-- Bytes and permissions the caller must own before setting up record_at. -/
structure RecordAtOwned (base : Word) (s : State) : Prop where
  leafImage : Quic.RecordAt.ARM64.HasImage (instructionAddress base 63 - 2508) s.mem
  leafFrame : Separated (instructionAddress base 63 - 2508) 48 s.sp 176
  leafExtent : (region (instructionAddress base 63 - 2508) 48).Valid
  connExtent : (region (value s 19#5) 2216).Valid
  stackExtent : (region s.sp 176).Valid
  connAligned : (value s 19#5).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  connApart : Separated (value s 19#5) 2216 s.sp 176
  readHead : s.mem.canRead (value s 19#5 + 2208) 8 = true
  readBase : s.mem.canRead (value s 19#5 + 2192) 8 = true
  readCap : s.mem.canRead (value s 19#5 + 2200) 8 = true
  readIndex : s.mem.canRead (s.sp + 96) 8 = true
  writeResult : s.mem.canWrite (s.sp + 104) 8 = true
  fields : Quic.RecordAt.RingLayout (s.mem.read64 (value s 19#5 + 2192))
    (s.mem.read64 (value s 19#5 + 2208)) (s.mem.read64 (value s 19#5 + 2200)) (value s 24#5)

private theorem record_input_preserved (s a : State)
    (apart : Separated (value s 19#5) 2216 s.sp 176)
    (mem : a.mem = s.mem.write64 (s.sp + 96) (value s 24#5))
    (off : Nat) (fit : off + 8 ≤ 2216) :
    a.mem.read64 (value s 19#5 + BitVec.ofNat 64 off) =
      s.mem.read64 (value s 19#5 + BitVec.ofNat 64 off) := by
  rw [mem]
  apply (wordStable s.mem _ _ _ ?_).2.2
  intro i hi j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change value s 19#5 + BitVec.ofNat 64 (off + i) ≠ (s.sp + BitVec.ofNat 64 96) + BitVec.ofNat 64 j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart _ (by omega) _ (by omega)

theorem record_at_ready (base : Word) (s a : State) (owned : RecordAtOwned base s)
    (pc : a.pc = instructionAddress base 63 - 2508)
    (mem : a.mem = s.mem.write64 (s.sp + 96) (value s 24#5))
    (sp : a.sp = s.sp) (live : a.status = .Running)
    (conn : value a 0#5 = value s 19#5) (input : value a 1#5 = s.sp + 96)
    (result : value a 2#5 = s.sp + 104) :
    Quic.RecordAt.ARM64.EqualEntry (instructionAddress base 63 - 2508) a := by
  have conn' : a.readReg64 (.gpr 0) = value s 19#5 := conn
  have input' : a.readReg64 (.gpr 1) = s.sp + 96 := input
  have result' : a.readReg64 (.gpr 2) = s.sp + 104 := result
  have within (off : Nat) (fit : off + 8 ≤ 176) :
      (s.sp + BitVec.ofNat 64 off).toNat = s.sp.toNat + off := by
    have h := owned.stackExtent
    change s.sp.toNat + 176 ≤ 2^64 at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have inputNat : (s.sp + 96).toNat = s.sp.toNat + 96 := within 96 (by decide)
  have resultNat : (s.sp + 104).toNat = s.sp.toNat + 104 := within 104 (by decide)
  have indexExtent : (region (s.sp + 96) 8).Valid := by
    change (s.sp + 96).toNat + 8 ≤ 2^64
    rw [inputNat]
    have fit : s.sp.toNat + 176 ≤ 2^64 := owned.stackExtent
    omega
  have outputExtent : (region (s.sp + 104) 8).Valid := by
    change (s.sp + 104).toNat + 8 ≤ 2^64
    rw [resultNat]
    have fit : s.sp.toNat + 176 ≤ 2^64 := owned.stackExtent
    omega
  have inputAligned : (s.sp + 96).toNat % 8 = 0 := by rw [inputNat]; have h := owned.stackAligned; omega
  have resultAligned : (s.sp + 104).toNat % 8 = 0 := by rw [resultNat]; have h := owned.stackAligned; omega
  have leafImage : Quic.RecordAt.ARM64.HasImage (instructionAddress base 63 - 2508) a.mem := by
    rw [mem]
    apply Quic.RecordAt.ARM64.preserveImage64 owned.leafImage _ (value s 24#5)
    intro i hi j hj same
    apply owned.leafFrame j hj (96 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact same.symm
  have indexAligned : (a.readReg64 (.gpr 1)).toNat % 8 = 0 := by rw [input']; exact inputAligned
  have outputAligned : (a.readReg64 (.gpr 2)).toNat % 8 = 0 := by rw [result']; exact resultAligned
  have read (ptr : Word) (permit : s.mem.canRead ptr 8 = true) :
      a.mem.canRead ptr 8 = true := by
    rw [mem]
    exact write64_canRead _ _ _ _ _ permit
  refine ⟨leafImage, live, pc, conn' ▸ owned.connAligned, indexAligned, outputAligned,
    sp ▸ owned.stackAligned, conn' ▸ owned.connExtent, input' ▸ indexExtent,
    result' ▸ outputExtent, owned.leafExtent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conn']; exact read _ owned.readHead
  · rw [input']; exact read _ owned.readIndex
  · rw [conn']; exact read _ owned.readBase
  · rw [conn']; exact read _ owned.readCap
  · rw [result', mem, write64_canWrite]; exact owned.writeResult
  · intro i hi j hj same
    rw [result', conn'] at same
    apply owned.connApart j hj (104 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact same.symm
  · rw [result', input']
    exact frameWordsSeparated s.sp 104 96 (by decide) (by decide) (by decide)
  · intro i hi j hj same
    rw [result'] at same
    apply owned.leafFrame j hj (104 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact same.symm
  · rw [conn', input']
    have low : a.mem.read64 (value s 19#5 + 0x890) = s.mem.read64 (value s 19#5 + 2192) :=
      record_input_preserved s a owned.connApart mem 2192 (by decide)
    have head : a.mem.read64 (value s 19#5 + 0x8a0) = s.mem.read64 (value s 19#5 + 2208) :=
      record_input_preserved s a owned.connApart mem 2208 (by decide)
    have cap : a.mem.read64 (value s 19#5 + 0x898) = s.mem.read64 (value s 19#5 + 2200) :=
      record_input_preserved s a owned.connApart mem 2200 (by decide)
    rw [low, head, cap, mem, word_roundtrip]
    exact owned.fields

/-- Execute the scanner's setup, the linked record-index leaf, and its
continuation. The scanner advances once, even if the slot is retired. -/
theorem record_at_linked (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 58) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (writeIndex : s.mem.canWrite (s.sp + 96) 8 = true)
    (readResult : s.mem.canRead (s.sp + 104) 8 = true)
    (owned : RecordAtOwned base s)
    (offset : Word)
    (offsetEq : offset = (Quic.RecordAt.offset
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2192)))
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2208)))
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2200)))
      (UInt64.ofBitVec (value s 24#5))).toBitVec)
    (addressFits : (value s 27#5).toNat + offset.toNat < 2^64)
    (indexFits : (value s 24#5).toNat + 1 < 2^64) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = instructionAddress base 67 ∧
      t.mem = (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) offset ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      (value t 0#5).toNat = (value s 27#5).toNat + offset.toNat ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 →
        r ≠ 24#5 → r ≠ 30#5 → value t r = value s r := by
  obtain ⟨a, setup, aPC, aMem, aSP, aLive, aImage, aConn, aInput, aResult, aLR, aRegs⟩ :=
    record_at_call base s image running pc aligned writeIndex frame
  have aReady := record_at_ready base s a owned aPC aMem aSP aLive aConn aInput aResult
  have aIndex : a.mem.read64 (s.sp + 96) = value s 24#5 := by rw [aMem, word_roundtrip]
  have reference : Quic.RecordAt.ARM64.referenceValue a = offset := by
    change (Quic.RecordAt.offset
      (UInt64.ofBitVec (a.mem.read64 (value a 0#5 + 2192)))
      (UInt64.ofBitVec (a.mem.read64 (value a 0#5 + 2208)))
      (UInt64.ofBitVec (a.mem.read64 (value a 0#5 + 2200)))
      (UInt64.ofBitVec (a.mem.read64 (value a 1#5)))).toBitVec = offset
    rw [aConn, aInput, aIndex]
    have low : a.mem.read64 (value s 19#5 + 2192) = s.mem.read64 (value s 19#5 + 2192) :=
      record_input_preserved s a owned.connApart aMem 2192 (by decide)
    have head : a.mem.read64 (value s 19#5 + 2208) = s.mem.read64 (value s 19#5 + 2208) :=
      record_input_preserved s a owned.connApart aMem 2208 (by decide)
    have capacity : a.mem.read64 (value s 19#5 + 2200) = s.mem.read64 (value s 19#5 + 2200) :=
      record_input_preserved s a owned.connApart aMem 2200 (by decide)
    rw [low, head, capacity]
    exact offsetEq.symm
  obtain ⟨b, leafEvents, leafRun, _, bPC, bMem, bSP, bLive, _, bRegs⟩ := record_at_leaf base a aReady
  rw [aLR] at bPC
  rw [aResult, reference] at bMem
  have bStack := bSP.trans aSP
  have bImage : HasImage base b.mem := by
    rw [bMem]
    exact stableImage base _ _ _ aImage (stackWordSeparated base s.sp 104 frame (by decide))
  have bAligned : b.spAligned = true := by simpa only [State.spAligned, bStack] using aligned
  have bRead : b.mem.canRead (b.sp + 104) 8 = true := by
    rw [bStack, bMem, aMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ readResult)
  have bBase : value b 27#5 = value s 27#5 :=
    (bRegs 27#5 (by decide) (by decide) (by decide)).trans (aRegs 27#5 (by decide) (by decide) (by decide) (by decide))
  have bIndex : value b 24#5 = value s 24#5 :=
    (bRegs 24#5 (by decide) (by decide) (by decide)).trans (aRegs 24#5 (by decide) (by decide) (by decide) (by decide))
  have bFits : (value b 27#5).toNat + (b.mem.read64 (b.sp + 104)).toNat < 2^64 := by
    rw [bBase, bStack, bMem, word_roundtrip]
    exact addressFits
  have bIndexFits : (value b 24#5).toNat + 1 < 2^64 := by rw [bIndex]; exact indexFits
  obtain ⟨t, continuation, tPC, tMem, tSP, tLive, tAddress, tIndex, tRegs⟩ :=
    record_at_resume base b bImage bLive bPC bAligned bRead bFits bIndexFits
  rw [bBase, bStack, bMem, word_roundtrip] at tAddress
  rw [bIndex] at tIndex
  have memory := tMem.trans bMem
  rw [aMem] at memory
  have whole := fetchedAppend base s a t _ _ setup (fetchedAppend base a b t _ _ leafRun continuation)
  refine ⟨t, _, whole, tPC, memory, tSP.trans bStack, tLive, tMem.symm ▸ bImage, tAddress, tIndex, ?_⟩
  intro r h0 h1 h2 h3 h4 h24 h30
  exact (tRegs r h0 h24).trans ((bRegs r h0 h3 h4).trans (aRegs r h0 h1 h2 h30))

end Quic.DetectLoss.ARM64
