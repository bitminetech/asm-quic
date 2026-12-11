import Proofs.QuicDetectLossARM64RecordAt
import Proofs.QuicDetectLossARM64Classify
import Proofs.QuicDetectLossARM64Pending

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev addr := instructionAddress

private theorem ring_ownership_after_count (base : Word) (s t : State)
    (owned : RecordAtOwned base s) (mem : t.mem = s.mem) (sp : t.sp = s.sp)
    (connection : value t 19#5 = value s 19#5) (index : value t 24#5 = value s 24#5) :
    RecordAtOwned base t := by
  constructor
  · rw [mem]; exact owned.leafImage
  · rw [sp]; exact owned.leafFrame
  · exact owned.leafExtent
  · rw [connection]; exact owned.connExtent
  · rw [sp]; exact owned.stackExtent
  · rw [connection]; exact owned.connAligned
  · rw [sp]; exact owned.stackAligned
  · rw [connection, sp]; exact owned.connApart
  · rw [mem, connection]; exact owned.readHead
  · rw [mem, connection]; exact owned.readBase
  · rw [mem, connection]; exact owned.readCap
  · rw [mem, sp]; exact owned.readIndex
  · rw [mem, sp]; exact owned.writeResult
  · rw [mem, connection, index]; exact owned.fields

def recordOffset (s : State) : Word :=
  (Quic.RecordAt.offset
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2192)))
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2208)))
      (UInt64.ofBitVec (s.mem.read64 (value s 19#5 + 2200)))
      (UInt64.ofBitVec (value s 24#5))).toBitVec

/-- Acquire one occupied ring slot through the linked count gate and
lookup. The occupied bound and the reference offset identify its address. -/
theorem acquire_ring_slot (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 55) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (readCount : s.mem.canRead (value s 19#5 + 2216) 8 = true)
    (within : (value s 24#5).toNat < (s.mem.read64 (value s 19#5 + 2216)).toNat)
    (writeIndex : s.mem.canWrite (s.sp + 96) 8 = true)
    (readResult : s.mem.canRead (s.sp + 104) 8 = true)
    (owned : RecordAtOwned base s)
    (addressFits : (value s 27#5).toNat + (recordOffset s).toNat < 2^64) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 67 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem = (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s) ∧
      value t 0#5 = value s 27#5 + recordOffset s ∧ (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 9#5 →
        r ≠ 24#5 → r ≠ 30#5 → value t r = value s r := by
  obtain ⟨a, guard, aPC, aMem, aSP, aLive, aRegs⟩ :=
    ring_count_guard base s image running pc readCount
  rw [if_neg (Nat.not_le_of_gt within)] at aPC
  have aImage : HasImage base a.mem := by rw [aMem]; exact image
  have aAligned : a.spAligned = true := by simpa only [State.spAligned, aSP] using aligned
  have aFrame : Separated base (4 * words.length) a.sp 176 := by rw [aSP]; exact frame
  have aIndex : a.mem.canWrite (a.sp + 96) 8 = true := by rw [aMem, aSP]; exact writeIndex
  have aOutput : a.mem.canRead (a.sp + 104) 8 = true := by rw [aMem, aSP]; exact readResult
  have aOwned : RecordAtOwned base a :=
    ring_ownership_after_count base s a owned aMem aSP (aRegs 19#5 (by decide)) (aRegs 24#5 (by decide))
  have aOffset : recordOffset a = recordOffset s := by
    unfold recordOffset
    rw [aMem, aRegs 19#5 (by decide), aRegs 24#5 (by decide)]
  have aFits : (value a 27#5).toNat + (recordOffset s).toNat < 2^64 := by
    rw [aRegs 27#5 (by decide)]
    exact addressFits
  have aIndexFits : (value a 24#5).toNat + 1 < 2^64 := by
    rw [aRegs 24#5 (by decide)]
    have countBound := (s.mem.read64 (value s 19#5 + 2216)).isLt
    omega
  obtain ⟨t, lookupTrace, lookup, tPC, tMem, tSP, tLive, tImage, pointer, index, regs⟩ :=
    record_at_linked base a aImage aLive aPC aAligned aFrame aIndex aOutput aOwned
      (recordOffset s) aOffset.symm aFits aIndexFits
  have memory : t.mem = (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s) := by
    rw [tMem, aMem, aSP, aRegs 24#5 (by decide)]
  have address : value t 0#5 = value s 27#5 + recordOffset s := by
    apply BitVec.eq_of_toNat_eq
    rw [pointer, aRegs 27#5 (by decide), BitVec.toNat_add, Nat.mod_eq_of_lt addressFits]
  rw [aRegs 24#5 (by decide)] at index
  have run := fetchedAppend base s a t _ _ guard lookup
  refine ⟨t, _, run, tPC, tSP.trans aSP, tLive, tImage, memory, address, index, ?_⟩
  intro r h0 h1 h2 h3 h4 h9 h24 h30
  exact (regs r h0 h1 h2 h3 h4 h24 h30).trans (aRegs r h9)

def recordEligible (info number space largest : Word) : Prop :=
  info &&& 0x1000000 ≠ 0#64 ∧ (info >>> (16 : Nat)) &&& 255 = space ∧ number.toNat ≤ largest.toNat

instance (info number space largest : Word) : Decidable (recordEligible info number space largest) := by
  unfold recordEligible
  infer_instance

/-- From the sent-count loop head to skip, pending, or lost. The owned
unmodified ring slot supplies the logical fields used by the RFC decision. -/
theorem scan_ring_slot (base : Word) (s : State) (now latest smooth : Word)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 55) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (readCount : s.mem.canRead (value s 19#5 + 2216) 8 = true)
    (within : (value s 24#5).toNat < (s.mem.read64 (value s 19#5 + 2216)).toNat)
    (writeIndex : s.mem.canWrite (s.sp + 96) 8 = true)
    (readResult : s.mem.canRead (s.sp + 104) 8 = true)
    (owned : RecordAtOwned base s)
    (pointer : Word) (pointerEq : pointer = value s 27#5 + recordOffset s)
    (addressFits : (value s 27#5).toNat + (recordOffset s).toNat < 2^64)
    (recordApart : Separated pointer 24 s.sp 176)
    (readRecord : ∀ off : Nat, off ∈ [0, 8, 16] →
      s.mem.canRead (pointer + BitVec.ofNat 64 off) 8 = true)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : value s 23#5 = wordCutoff now (wordDelay latest smooth)) :
    let info := s.mem.read64 (pointer + 16)
    let number := s.mem.read64 pointer
    let sent := s.mem.read64 (pointer + 8)
    let eligible := recordEligible info number (value s 20#5) (value s 25#5)
    let lost := ThresholdLoss now.toNat latest.toNat smooth.toNat (value s 25#5).toNat
      ⟨0, number.toNat, sent.toNat, false, false⟩
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base (if eligible then if lost then 91 else 84 else 55) ∧
      t.mem = (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s) ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 0#5 = pointer ∧ value t 9#5 = info ∧
      (eligible → value t 10#5 = number ∧ value t 11#5 = sent) ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 → value t r = value s r := by
  obtain ⟨a, trace, lookup, aPC, aSP, aLive, aImage, aMem, aPtr, aIndex, aRegs⟩ :=
    acquire_ring_slot base s image running pc aligned frame readCount within writeIndex readResult owned addressFits
  have addrA : value a 0#5 = pointer := aPtr.trans pointerEq.symm
  have readable (off : Nat) (allowed : off ∈ [0, 8, 16]) :
      a.mem.canRead (pointer + BitVec.ofNat 64 off) 8 = true := by
    rw [aMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (readRecord off allowed))
  have aInfo : a.mem.canRead (value a 0#5 + 16) 8 = true := by rw [addrA]; exact readable 16 (by decide)
  have aNumber : a.mem.canRead (value a 0#5) 8 = true := by
    rw [addrA]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readable 0 (by decide)
  have aTime : a.mem.canRead (value a 0#5 + 8) 8 = true := by rw [addrA]; exact readable 8 (by decide)
  have aFixed (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 29) (ix : r ≠ 24#5) :
      value a r = value s r := by
    apply aRegs r _ _ _ _ _ _ ix
    all_goals intro h; subst r; revert lo hi; decide
  have aCutoff : value a 23#5 = wordCutoff now (wordDelay latest smooth) := by
    rw [aFixed 23#5 (by decide) (by decide) (by decide)]
    exact cutoffReady
  obtain ⟨t, classifyTrace, classify, target, tMem, tSP, tLive, info, fields, regs⟩ :=
    classify_record base a now latest smooth aImage aLive aPC aInfo aNumber aTime finiteNow aCutoff
  have keepRecord (off : Nat) (fit : off + 8 ≤ 24) :
      a.mem.read64 (pointer + BitVec.ofNat 64 off) = s.mem.read64 (pointer + BitVec.ofNat 64 off) := by
    have apart (localOff : Nat) (space : localOff + 8 ≤ 176) :
        Separated (pointer + BitVec.ofNat 64 off) 8 (s.sp + BitVec.ofNat 64 localOff) 8 := by
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc s.sp, ← BitVec.ofNat_add]
      exact recordApart _ (by omega) _ (by omega)
    rw [aMem]
    have input := (wordStable s.mem (s.sp + 96) _ (value s 24#5) (apart 96 (by decide))).2.2
    have output := (wordStable (s.mem.write64 (s.sp + 96) (value s 24#5)) (s.sp + 104)
      _ (recordOffset s) (apart 104 (by decide))).2.2
    exact output.trans input
  have unchangedInfo : a.mem.read64 (pointer + 16) = s.mem.read64 (pointer + 16) :=
    keepRecord 16 (by decide)
  have unchangedNumber : a.mem.read64 pointer = s.mem.read64 pointer := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keepRecord 0 (by decide)
  have unchangedTime : a.mem.read64 (pointer + 8) = s.mem.read64 (pointer + 8) :=
    keepRecord 8 (by decide)
  have sameEligible : selectedRecord a =
      recordEligible (s.mem.read64 (pointer + 16)) (s.mem.read64 pointer) (value s 20#5) (value s 25#5) := by
    change (a.mem.read64 (value a 0#5 + 16) &&& 0x1000000 ≠ 0#64 ∧
      (a.mem.read64 (value a 0#5 + 16) >>> (16 : Nat)) &&& 255 = value a 20#5 ∧
      (a.mem.read64 (value a 0#5)).toNat ≤ (value a 25#5).toNat) = _
    rw [addrA, unchangedInfo, unchangedNumber,
      aFixed 20#5 (by decide) (by decide) (by decide), aFixed 25#5 (by decide) (by decide) (by decide)]
    rfl
  have sameLost : recordLost a now latest smooth =
      ThresholdLoss now.toNat latest.toNat smooth.toNat (value s 25#5).toNat
        ⟨0, (s.mem.read64 pointer).toNat, (s.mem.read64 (pointer + 8)).toNat, false, false⟩ := by
    change ThresholdLoss now.toNat latest.toNat smooth.toNat (value a 25#5).toNat
      ⟨0, (a.mem.read64 (value a 0#5)).toNat, (a.mem.read64 (value a 0#5 + 8)).toNat, false, false⟩ = _
    rw [addrA, unchangedNumber, unchangedTime, aFixed 25#5 (by decide) (by decide) (by decide)]
  have whole := fetchedAppend base s a t _ _ lookup classify
  refine ⟨t, _, whole, ?_, tMem.trans aMem, tSP.trans aSP, tLive, tMem.symm ▸ aImage, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sameEligible, sameLost] using target
  · exact (regs 0#5 (by decide) (by decide) (by decide) (by decide)).trans addrA
  · change value t 9#5 = a.mem.read64 (value a 0#5 + 16) at info
    rwa [addrA, unchangedInfo] at info
  · intro yes
    have active : selectedRecord a := sameEligible.symm ▸ yes
    obtain ⟨n, time⟩ := fields active
    change value t 10#5 = a.mem.read64 (value a 0#5) at n
    change value t 11#5 = a.mem.read64 (value a 0#5 + 8) at time
    rw [addrA, unchangedNumber] at n
    rw [addrA, unchangedTime] at time
    exact ⟨n, time⟩
  · exact (congrArg BitVec.toNat (regs 24#5 (by decide) (by decide) (by decide) (by decide))).trans aIndex
  · intro r lo hi ix
    apply (regs r _ _ _ _).trans (aFixed r lo hi ix)
    all_goals intro h; subst r; revert lo; decide

/-- Ownership of the next occupied ring slot and private lookup words. -/
structure RingSlotReady (base : Word) (s : State) : Prop where
  frame : Separated base (4 * words.length) s.sp 176
  readCount : s.mem.canRead (value s 19#5 + 2216) 8 = true
  within : (value s 24#5).toNat < (s.mem.read64 (value s 19#5 + 2216)).toNat
  writeIndex : s.mem.canWrite (s.sp + 96) 8 = true
  readResult : s.mem.canRead (s.sp + 104) 8 = true
  owned : RecordAtOwned base s
  addressFits : (value s 27#5).toNat + (recordOffset s).toNat < 2^64
  recordApart : Separated (value s 27#5 + recordOffset s) 24 s.sp 176
  readRecord : ∀ off : Nat, off ∈ [0, 8, 16] →
    s.mem.canRead (value s 27#5 + recordOffset s + BitVec.ofNat 64 off) 8 = true

/-- The skipped and eligible-pending iterations return to the scan head
with an incremented index and the RFC pending minimum, if applicable. -/
theorem no_loss_iteration (base : Word) (s : State) (now latest smooth : Word)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 55) (aligned : s.spAligned = true)
    (ready : RingSlotReady base s)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : value s 23#5 = wordCutoff now (wordDelay latest smooth))
    (delayReady : value s 22#5 = wordDelay latest smooth)
    (timerReadable : s.mem.canRead (value s 21#5 + 56) 8 = true)
    (timerWritable : s.mem.canWrite (value s 21#5 + 56) 8 = true)
    (timerCode : Separated base (4 * words.length) (value s 21#5 + 56) 8)
    (timerApart : Separated (value s 21#5 + 56) 8 s.sp 176)
    (prior : Option Nat)
    (timerValue : (s.mem.read64 (value s 21#5 + 56)).toNat = encodeLossTime prior)
    (survives : let pointer := value s 27#5 + recordOffset s
      let number := s.mem.read64 pointer
      let sent := s.mem.read64 (pointer + 8)
      let info := s.mem.read64 (pointer + 16)
      recordEligible info number (value s 20#5) (value s 25#5) →
      ¬ ThresholdLoss now.toNat latest.toNat smooth.toNat (value s 25#5).toNat
        ⟨0, number.toNat, sent.toNat, false, false⟩) :
    let pointer := value s 27#5 + recordOffset s
    let number := s.mem.read64 pointer
    let sent := s.mem.read64 (pointer + 8)
    let info := s.mem.read64 (pointer + 16)
    let eligible := recordEligible info number (value s 20#5) (value s 25#5)
    let scratch := (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s)
    let timer := value s 21#5 + 56
    let overflow := 2^64 ≤ sent.toNat + (wordDelay latest smooth).toNat
    let new := retainDeadline latest smooth (s.mem.read64 timer) sent
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem = (if eligible ∧ ¬ overflow then scratch.write64 timer new else scratch) ∧
      (t.mem.read64 timer).toNat = encodeLossTime (if eligible then
        earliest prior (sent.toNat + lossDelay latest.toNat smooth.toNat) else prior) ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 → value t r = value s r := by
  let pointer := value s 27#5 + recordOffset s
  let number := s.mem.read64 pointer
  let sent := s.mem.read64 (pointer + 8)
  let info := s.mem.read64 (pointer + 16)
  let eligible := recordEligible info number (value s 20#5) (value s 25#5)
  let timer := value s 21#5 + 56
  let overflow := 2^64 ≤ sent.toNat + (wordDelay latest smooth).toNat
  obtain ⟨a, trace, head, target, aMem, aSP, aLive, aImage, aPtr, aInfo, fields, aIndex, aRegs⟩ :=
    scan_ring_slot base s now latest smooth image running pc aligned ready.frame ready.readCount ready.within
      ready.writeIndex ready.readResult ready.owned pointer rfl ready.addressFits ready.recordApart
      ready.readRecord finiteNow cutoffReady
  have outside (off : Nat) (fit : off + 8 ≤ 176) :
      Separated timer 8 (s.sp + BitVec.ofNat 64 off) 8 := by
    intro i hi j hj
    rw [BitVec.add_assoc s.sp, ← BitVec.ofNat_add]
    exact timerApart i hi _ (by omega)
  have keepTimer : a.mem.read64 timer = s.mem.read64 timer := by
    rw [aMem]
    have input := (wordStable s.mem (s.sp + 96) timer (value s 24#5) (outside 96 (by decide))).2.2
    have output := (wordStable (s.mem.write64 (s.sp + 96) (value s 24#5)) (s.sp + 104)
      timer (recordOffset s) (outside 104 (by decide))).2.2
    exact output.trans input
  by_cases selected : eligible
  · have separate : value a 21#5 + 56 = timer :=
      congrArg (fun x : Word => x + 56) (aRegs 21#5 (by decide) (by decide) (by decide))
    have aRead : a.mem.canRead (value a 21#5 + 56) 8 = true := by
      rw [separate, aMem]
      exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ timerReadable)
    have aWrite : a.mem.canWrite (value a 21#5 + 56) 8 = true := by
      rw [separate, aMem, write64_canWrite, write64_canWrite]
      exact timerWritable
    have aSeparate : Separated base (4 * words.length) (value a 21#5 + 56) 8 := by
      rw [separate]
      exact timerCode
    have aTimer : (a.mem.read64 (value a 21#5 + 56)).toNat = encodeLossTime prior := by
      rw [separate, keepTimer]
      exact timerValue
    have aDelay : value a 22#5 = wordDelay latest smooth :=
      (aRegs 22#5 (by decide) (by decide) (by decide)).trans delayReady
    change a.pc = addr base (if eligible then if ThresholdLoss now.toNat latest.toNat smooth.toNat
      (value s 25#5).toNat ⟨0, number.toNat, sent.toNat, false, false⟩ then 91 else 84 else 55) at target
    rw [if_pos selected, if_neg (survives selected)] at target
    obtain ⟨t, finish, pending, exit, sp, live, code, mem, result, regs⟩ :=
      retain_pending_timer base a latest smooth aImage aLive target aDelay aRead aWrite aSeparate prior aTimer
    have aSent := (fields selected).2
    change value a 11#5 = sent at aSent
    rw [separate, aSent, aDelay, keepTimer] at mem
    rw [separate, aSent] at result
    have whole := fetchedAppend base s a t _ _ head pending
    refine ⟨t, _, whole, exit, sp.trans aSP, live, code, ?_, ?_, ?_, ?_⟩
    · rw [aMem] at mem
      by_cases over : overflow
      · rw [if_pos over] at mem
        rw [if_neg (show ¬ (eligible ∧ ¬ overflow) from fun h => h.2 over)]
        exact mem
      · rw [if_neg over] at mem
        rw [if_pos (show eligible ∧ ¬ overflow from ⟨selected, over⟩)]
        exact mem
    · rw [if_pos selected]
      exact result
    · exact (congrArg BitVec.toNat (regs 24#5 (by decide) (by decide))).trans aIndex
    · intro r lo hi ix
      apply (regs r _ _).trans (aRegs r lo hi ix)
      all_goals intro h; subst r; revert lo; decide
  · change a.pc = addr base (if eligible then _ else 55) at target
    rw [if_neg selected] at target
    refine ⟨a, _, head, target, aSP, aLive, aImage, ?_, ?_, aIndex, aRegs⟩
    · rw [if_neg (show ¬ (eligible ∧ ¬ overflow) from fun h => selected h.1)]
      exact aMem
    · rw [if_neg selected, keepTimer]
      exact timerValue

end Quic.DetectLoss.ARM64
