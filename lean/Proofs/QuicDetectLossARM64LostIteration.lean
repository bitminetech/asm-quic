import Proofs.QuicDetectLossARM64Iteration
import Proofs.QuicDetectLossARM64Lost

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev addr := instructionAddress

private theorem history_mem_write (m : Memory) (atWord cursor : Word) (datum : Word)
    (rows : List HistoryEntry)
    (apart : Separated cursor (24 * rows.length) atWord 8)
    (layout : HistoryWords m cursor rows) :
    HistoryWords (m.write64 atWord datum) cursor rows := by
  induction rows generalizing cursor with
  | nil => exact trivial
  | cons row rest ih =>
    obtain ⟨readTime, readInfo, time, info, tail⟩ := layout
    have wordApart (offset : Nat) (fit : offset + 8 ≤ 24) :
        Separated (cursor + BitVec.ofNat 64 offset) 8 atWord 8 := by
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart _ (by simp [List.length_cons, Nat.mul_succ]; omega) _ hj
    obtain ⟨timeGrant, _, timeWord⟩ := wordStable m atWord (cursor + 8) datum (wordApart 8 (by decide))
    obtain ⟨infoGrant, _, infoWord⟩ := wordStable m atWord (cursor + 16) datum (wordApart 16 (by decide))
    refine ⟨timeGrant.trans readTime, infoGrant.trans readInfo, ?_, ?_, ?_⟩
    · rw [timeWord]; exact time
    · rw [infoWord]; exact info
    · apply ih _ _ tail
      intro i hi j hj
      rw [BitVec.add_assoc]
      change cursor + (BitVec.ofNat 64 24 + BitVec.ofNat 64 i) ≠ atWord + BitVec.ofNat 64 j
      rw [← BitVec.ofNat_add]
      exact apart _ (by simp [List.length_cons, Nat.mul_succ]; omega) _ hj

def slotScratchInput (s : State) : State :=
  let pointer := value s 27#5 + recordOffset s
  let info := s.mem.read64 (pointer + 16)
  let sent := s.mem.read64 (pointer + 8)
  let memory := (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s)
  (set (set s 9 info) 11 sent).setMem memory

/-- The slot lookup changes private scratch, which is disjoint from the
read-only chronological trailer rows and cursor words. -/
private theorem transport_sweep (base : Word) (s a : State) (rows : List HistoryEntry) (old : Option SpanSweep)
    (sent : Word) (time : value a 11#5 = sent) (sp : a.sp = s.sp)
    (mem : a.mem = (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s))
    (owned : SweepOwned base s rows old sent)
    (historyApart : Separated (s.mem.read64 (s.sp + 128)) (24 * rows.length) s.sp 176) :
    SweepOwned base a rows old (value a 11#5) := by
  let inputMem := s.mem.write64 (s.sp + 96) (value s 24#5)
  have before (offset : Nat) (lo : 128 ≤ offset) (hi : offset + 8 ≤ 176) :
      a.mem.read64 (s.sp + BitVec.ofNat 64 offset) = s.mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
    rw [mem]
    have input := (wordStable s.mem (s.sp + 96) _ (value s 24#5)
      (frameWordsSeparated s.sp offset 96 hi (by decide) (Or.inr (by omega)))).2.2
    have output := (wordStable inputMem (s.sp + 104) _ (recordOffset s)
      (frameWordsSeparated s.sp offset 104 hi (by decide) (Or.inr (by omega)))).2.2
    exact output.trans input
  have cursor : a.mem.read64 (s.sp + 128) = s.mem.read64 (s.sp + 128) := before 128 (by decide) (by decide)
  have count : a.mem.read64 (s.sp + 136) = s.mem.read64 (s.sp + 136) := before 136 (by decide) (by decide)
  have earliest : a.mem.read64 (s.sp + 144) = s.mem.read64 (s.sp + 144) := before 144 (by decide) (by decide)
  have latest : a.mem.read64 (s.sp + 152) = s.mem.read64 (s.sp + 152) := before 152 (by decide) (by decide)
  have maximum : a.mem.read64 (s.sp + 160) = s.mem.read64 (s.sp + 160) := before 160 (by decide) (by decide)
  have apart (offset : Nat) (fit : offset + 8 ≤ 176) :
      Separated (s.mem.read64 (s.sp + 128)) (24 * rows.length) (s.sp + BitVec.ofNat 64 offset) 8 := by
    intro i hi j hj
    rw [BitVec.add_assoc s.sp, ← BitVec.ofNat_add]
    exact historyApart _ hi _ (by omega)
  constructor
  · rw [sp, cursor, mem]
    exact history_mem_write inputMem _ _ _ rows (apart 104 (by decide))
      (history_mem_write s.mem _ _ _ rows (apart 96 (by decide)) owned.history)
  · exact owned.capacity
  · rw [sp, count]; exact owned.count
  · rw [sp]; exact owned.frame
  · intro off index
    rw [sp, mem, write64_canWrite, write64_canWrite]
    exact owned.writable off index
  · intro off index
    rw [sp, mem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (owned.readable off index))
  · rw [sp, earliest, time]; exact owned.priorOrder
  · rw [sp, latest, time]; exact owned.previousOrder
  · rw [sp, earliest, latest, maximum]; exact owned.encodes

/-- Fully compose an occupied, newly lost slot from scan head to scan head.
The remove call is a typed premise pending the independent leaf proof. -/
theorem lost_iteration (base : Word) (s : State) (now latest smooth : Word)
    (rows : List HistoryEntry) (old : Option SpanSweep) (writes : Word → Prop)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 55) (aligned : s.spAligned = true)
    (ready : RingSlotReady base s)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : value s 23#5 = wordCutoff now (wordDelay latest smooth))
    (firstReadable : s.mem.canRead (value s 19#5 + 2288) 8 = true)
    (historyApart : Separated (s.mem.read64 (s.sp + 128)) (24 * rows.length) s.sp 176)
    (sweep : SweepOwned base s rows old (s.mem.read64 (value s 27#5 + recordOffset s + 8)))
    (eligible : let p := value s 27#5 + recordOffset s
      recordEligible (s.mem.read64 (p + 16)) (s.mem.read64 p) (value s 20#5) (value s 25#5))
    (lost : let p := value s 27#5 + recordOffset s
      ThresholdLoss now.toNat latest.toNat smooth.toNat (value s 25#5).toNat
        ⟨0, (s.mem.read64 p).toNat, (s.mem.read64 (p + 8)).toNat, false, false⟩)
    (removeReady : ∀ a : State, a.pc = addr base 127 → a.sp = s.sp →
      a.mem = lostScratch (slotScratchInput s) rows old → a.status = .Running →
      value a 0#5 = value s 27#5 + recordOffset s → value a 19#5 = value s 19#5 →
      value a 27#5 = value s 27#5 → LostRemovalPremise base writes a) :
    let pointer := value s 27#5 + recordOffset s
    let sent := s.mem.read64 (pointer + 8)
    let info := s.mem.read64 (pointer + 16)
    let beforeRemove := lostScratch (slotScratchInput s) rows old
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem.read64 (pointer + 16) = beforeRemove.read64 (pointer + 16) &&& ~~~(0x1000000 : Word) ∧
      (∀ address, ¬ writes address → t.mem.cells address = beforeRemove.cells address) ∧
      (value t 26#5).toNat = (if (info >>> (24 : Nat)) &&& 4 ≠ 0#64 then
        max sent.toNat (value s 26#5).toNat else (value s 26#5).toNat) ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 → r ≠ 26#5 → value t r = value s r := by
  let pointer := value s 27#5 + recordOffset s
  let sent := s.mem.read64 (pointer + 8)
  let info := s.mem.read64 (pointer + 16)
  obtain ⟨a, startEvents, start, target, aMem, aSP, aLive, aCode, aPtr, aInfo, fields, aIndex, aRegs⟩ :=
    scan_ring_slot base s now latest smooth image running pc aligned ready.frame ready.readCount ready.within
      ready.writeIndex ready.readResult ready.owned pointer rfl ready.addressFits ready.recordApart
      ready.readRecord finiteNow cutoffReady
  rw [if_pos eligible, if_pos lost] at target
  have aSent : value a 11#5 = sent := (fields eligible).2
  have aConn := aRegs 19#5 (by decide) (by decide) (by decide)
  have aBase := aRegs 27#5 (by decide) (by decide) (by decide)
  have aMax := aRegs 26#5 (by decide) (by decide) (by decide)
  have aAlign : a.spAligned = true := by simpa only [State.spAligned, aSP] using aligned
  have aReadable : a.mem.canRead (value a 19#5 + 2288) 8 = true := by
    rw [aConn, aMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ firstReadable)
  have aSweep : SweepOwned base a rows old (value a 11#5) :=
    transport_sweep base s a rows old sent aSent aSP aMem sweep historyApart
  have expectedMemory : lostScratch a rows old = lostScratch (slotScratchInput s) rows old := by
    have slotConn : value (slotScratchInput s) 19#5 = value s 19#5 := by
      simp [slotScratchInput, set, value, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have slotSent : value (slotScratchInput s) 11#5 = sent := by
      simp [slotScratchInput, sent, pointer, set, value, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have slotInfo : value (slotScratchInput s) 9#5 = info := by
      simp [slotScratchInput, info, pointer, set, value, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have slotSP : (slotScratchInput s).sp = s.sp := rfl
    have slotMem : (slotScratchInput s).mem = a.mem := aMem.symm
    simp only [lostScratch, lostElicit, aSent, aInfo, aConn, aSP, slotConn, slotSent, slotInfo, slotSP, slotMem, info]
  have aReady (b : State) (pc : b.pc = addr base 127) (sp : b.sp = a.sp)
      (mem : b.mem = lostScratch a rows old) (running : b.status = .Running)
      (record : value b 0#5 = value a 0#5) (conn : value b 19#5 = value a 19#5)
      (state : value b 27#5 = value a 27#5) : LostRemovalPremise base writes b :=
    removeReady b pc (sp.trans aSP) (mem.trans expectedMemory) running
      (record.trans aPtr) (conn.trans aConn) (state.trans aBase)
  obtain ⟨t, finishEvents, finish, loop, sp, live, code, inactive, frame, maximum, regs⟩ :=
    finish_lost_iteration base a rows old writes aCode aLive target aAlign aReadable aSweep aReady
  have whole := fetchedAppend base s a t _ _ start finish
  refine ⟨t, _, whole, loop, sp.trans aSP, live, code, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [expectedMemory, aPtr] at inactive
  · intro p unaffected
    rw [← expectedMemory]
    exact frame p unaffected
  · change (value t 26#5).toNat = (if (value a 9#5 >>> (24 : Nat)) &&& 4 ≠ 0#64 then
      max (value a 11#5).toNat (value a 26#5).toNat else (value a 26#5).toNat) at maximum
    rwa [aInfo, aSent, aMax] at maximum
  · exact (congrArg BitVec.toNat (regs 24#5 (by decide) (by decide) (by decide))).trans aIndex
  · intro r lo hi ix highest
    exact (regs r lo hi highest).trans (aRegs r lo hi ix)

end Quic.DetectLoss.ARM64
