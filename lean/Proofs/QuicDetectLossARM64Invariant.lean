import Proofs.QuicDetectLossARM64LostIteration
import Proofs.QuicDetectLossARM64Exit
import Proofs.QuicDetectLossARM64NewReno
import Proofs.QuicDetectLossARM64Persistent

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000

private abbrev addr := instructionAddress

/-- The scanner's entry snapshot. Slot positions refer to the original
occupied sequence. Neither loss removal nor cursor advancement reaps it. -/
structure ScanSnapshot where
  input : Expected.Input
  stateBase : Word
  connection : Word
  selectedSpace : Word
  stack : Word
  sendBase : Word
  sendHead : Word
  sendCapacity : Word
  historyBase : Word
  now : Word
  latestRTT : Word
  smoothRTT : Word

def prefixPackets (input : Expected.Input) (index : Nat) : List Packet :=
  (input.occupied.take index).filterMap Expected.Slot.live

def prefixResult (input : Expected.Input) (index : Nat) : Result :=
  detectAndRemove input.space input.now input.latestRTT input.smoothedRTT input.largestAcked
    (prefixPackets input index)

def prefixCursor (input : Expected.Input) (index : Nat) : List HistoryEntry × Option SpanSweep :=
  let lost := (prefixResult input index).lost
  match input.firstRTT with
  | none => (input.history, none)
  | some first =>
    let endpoints := lost.filter (fun p => p.ackEliciting && decide (first < p.timeSent))
    (endpoints.map Packet.timeSent).foldl cursorStep (input.history, none)

theorem prefix_zero (input : Expected.Input) :
    prefixResult input 0 = ⟨[], none⟩ ∧ prefixCursor input 0 = (input.history, none) := by
  have empty : prefixResult input 0 = ⟨[], none⟩ := by
    cases largest : input.largestAcked <;> simp [prefixResult, prefixPackets, detectAndRemove, largest]
  exact ⟨empty, by cases first : input.firstRTT <;> simp [prefixCursor, empty, first]⟩

private def clearSlot (input : Expected.Input) (packet : Packet) : Bool :=
  match input.largestAcked with
  | none => false
  | some largest =>
    eligible input.space largest packet &&
      isLost input.now (lossDelay input.latestRTT input.smoothedRTT) largest packet

/-- One occupied slot extends the RFC result by its live packet, if present. -/
def appendSlotResult (input : Expected.Input) (result : Result) (slot : Expected.Slot) : Result :=
  match input.largestAcked, slot.live with
  | some largest, some packet =>
    let delay := lossDelay input.latestRTT input.smoothedRTT
    if eligible input.space largest packet then
      if isLost input.now delay largest packet then
        ⟨result.lost ++ [packet], result.lossTime⟩
      else
        ⟨result.lost, earliest result.lossTime (packet.timeSent + delay)⟩
    else result
  | _, _ => result

theorem prefixResult_succ (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (slotAt : input.occupied[index]? = some slot) :
    prefixResult input (index + 1) = appendSlotResult input (prefixResult input index) slot := by
  have taken : input.occupied.take (index + 1) = input.occupied.take index ++ [slot] := by
    rw [List.take_add_one, slotAt]
    rfl
  unfold prefixResult prefixPackets
  rw [taken, List.filterMap_append]
  cases largest : input.largestAcked with
  | none => simp [detectAndRemove, appendSlotResult, largest]
  | some number =>
    cases live : slot.live with
    | none => simp [detectAndRemove, appendSlotResult, largest, live]
    | some packet =>
      cases included : eligible input.space number packet <;>
        cases lost : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) number packet <;>
        simp [detectAndRemove, appendSlotResult, largest, live, included, lost, List.filter_append]

theorem prefix_no_loss (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (slotAt : input.occupied[index]? = some slot)
    (notLost : ∀ packet, slot.live = some packet → clearSlot input packet = false) :
    (prefixResult input (index + 1)).lost = (prefixResult input index).lost ∧
      prefixCursor input (index + 1) = prefixCursor input index := by
  have lostUnchanged : (prefixResult input (index + 1)).lost = (prefixResult input index).lost := by
    rw [prefixResult_succ input index slot slotAt]
    cases largest : input.largestAcked with
    | none => simp [appendSlotResult, largest]
    | some number =>
      cases live : slot.live with
      | none => simp [appendSlotResult, largest, live]
      | some packet =>
        have notLostPacket := notLost packet live
        cases incl : eligible input.space number packet <;>
          cases lost : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) number packet <;>
          simp [clearSlot, largest, incl, lost] at notLostPacket <;>
          simp [appendSlotResult, largest, live, incl, lost]
  exact ⟨lostUnchanged, by unfold prefixCursor; rw [lostUnchanged]⟩

theorem prefix_pending_timer (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (largest : Nat) (packet : Packet) (latest smooth timer sent : Word)
    (slotAt : input.occupied[index]? = some slot) (hasLargest : input.largestAcked = some largest)
    (live : slot.live = some packet) (included : eligible input.space largest packet = true)
    (pending : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) largest packet = false)
    (latestValue : latest.toNat = input.latestRTT) (smoothValue : smooth.toNat = input.smoothedRTT)
    (sentValue : sent.toNat = packet.timeSent)
    (timerValue : timer.toNat = encodeLossTime (prefixResult input index).lossTime) :
    (retainDeadline latest smooth timer sent).toNat = encodeLossTime (prefixResult input (index + 1)).lossTime := by
  rw [prefixResult_succ input index slot slotAt]
  simpa [appendSlotResult, hasLargest, live, included, pending, latestValue, smoothValue, sentValue]
    using retainDeadline_correct latest smooth timer sent (prefixResult input index).lossTime timerValue

theorem prefix_lost (input : Expected.Input) (index : Nat) (slot : Expected.Slot) (packet : Packet)
    (slotAt : input.occupied[index]? = some slot) (live : slot.live = some packet)
    (lost : clearSlot input packet = true) :
    (prefixResult input (index + 1)).lost = (prefixResult input index).lost ++ [packet] ∧
    (prefixResult input (index + 1)).lossTime = (prefixResult input index).lossTime ∧
    latestInFlightLoss (prefixResult input (index + 1)).lost =
      (if packet.inFlight then max (latestInFlightLoss (prefixResult input index).lost) packet.timeSent
       else latestInFlightLoss (prefixResult input index).lost) ∧
    prefixCursor input (index + 1) =
      (if packet.ackEliciting && input.firstRTT.any (· < packet.timeSent) then
        cursorStep (prefixCursor input index) packet.timeSent
       else prefixCursor input index) := by
  have result : prefixResult input (index + 1) =
      ⟨(prefixResult input index).lost ++ [packet], (prefixResult input index).lossTime⟩ := by
    rw [prefixResult_succ input index slot slotAt]
    cases largest : input.largestAcked with
    | none => simp [clearSlot, largest] at lost
    | some number =>
      have facts := Bool.and_eq_true_iff.mp (by simpa [clearSlot, largest] using lost)
      simp [appendSlotResult, largest, live, facts.1, facts.2]
  refine ⟨congrArg Result.lost result, by rw [result], ?_, ?_⟩
  · simp [result, latestInFlightLoss, List.foldl_append]
  · simp only [prefixCursor, result]
    cases input.firstRTT with
    | none => simp
    | some first =>
      cases use : packet.ackEliciting && decide (first < packet.timeSent) <;>
        simp [List.filter_append, use, List.foldl_append]

/-- Encode a snapshot slot in the live byte array after the prefix is
processed. The removal leaf may clear a LIVE bit and process frame
references, but cannot overwrite the unprocessed part of the sent ring. -/
def SlotAtPrefix (snapshot : ScanSnapshot) (mem : Memory) (index : Nat)
    (j : Nat) (slot : Expected.Slot) : Prop :=
  let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
    (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
  let address := snapshot.stateBase + offset
  let info := mem.read64 (address + 16)
  let live := info &&& 0x1000000 ≠ 0#64
  offset.toNat = slot.offset ∧
  (match slot.live with
  | none => ¬ live
  | some packet =>
    (live ↔ ¬ (j < index ∧ clearSlot snapshot.input packet = true)) ∧
    (mem.read64 address).toNat = packet.number ∧
    (mem.read64 (address + 8)).toNat = packet.timeSent ∧
    ((info >>> (16 : Nat)) &&& 255).toNat = packet.space ∧
    (info &&& 0x4000000 ≠ 0#64 ↔ packet.inFlight = true) ∧
    (info &&& 0x2000000 ≠ 0#64 ↔ packet.ackEliciting = true) ∧
    ((info >>> (32 : Nat)) &&& 255).toNat = slot.frameCount)

theorem slot_at_prefix_zero (snapshot : ScanSnapshot) (mem : Memory) (j : Nat) (slot : Expected.Slot) :
    SlotAtPrefix snapshot mem 0 j slot ↔
      let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
        (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
      let address := snapshot.stateBase + offset
      let info := mem.read64 (address + 16)
      offset.toNat = slot.offset ∧
      (match slot.live with
      | none => info &&& 0x1000000 = 0#64
      | some packet =>
        info &&& 0x1000000 ≠ 0#64 ∧
        (mem.read64 address).toNat = packet.number ∧
        (mem.read64 (address + 8)).toNat = packet.timeSent ∧
        ((info >>> (16 : Nat)) &&& 255).toNat = packet.space ∧
        (info &&& 0x4000000 ≠ 0#64 ↔ packet.inFlight = true) ∧
        (info &&& 0x2000000 ≠ 0#64 ↔ packet.ackEliciting = true) ∧
        ((info >>> (32 : Nat)) &&& 255).toNat = slot.frameCount) := by
  cases live : slot.live <;> simp [SlotAtPrefix, live]

theorem slot_prefix_succ_other (snapshot : ScanSnapshot) (mem : Memory)
    (index j : Nat) (slot : Expected.Slot) (other : j ≠ index) :
    SlotAtPrefix snapshot mem (index + 1) j slot ↔ SlotAtPrefix snapshot mem index j slot := by
  have same : j < index + 1 ↔ j < index := by omega
  simp only [SlotAtPrefix, same]

theorem slot_prefix_succ_kept (snapshot : ScanSnapshot) (mem : Memory)
    (index : Nat) (slot : Expected.Slot)
    (kept : ∀ p, slot.live = some p → clearSlot snapshot.input p = false) :
    SlotAtPrefix snapshot mem (index + 1) index slot ↔ SlotAtPrefix snapshot mem index index slot := by
  cases live : slot.live with
  | none => simp [SlotAtPrefix, live]
  | some p => simp [SlotAtPrefix, live, kept p live]

theorem slot_prefix_succ_removed (snapshot : ScanSnapshot) (before after : Memory) (index : Nat)
    (slot : Expected.Slot) (packet : Packet)
    (live : slot.live = some packet) (lost : clearSlot snapshot.input packet = true)
    (previous : SlotAtPrefix snapshot before index index slot)
    (fields :
      let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
        (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat index)).toBitVec
      let address := snapshot.stateBase + offset
      after.read64 address = before.read64 address ∧
      after.read64 (address + 8) = before.read64 (address + 8) ∧
      after.read64 (address + 16) = before.read64 (address + 16) &&& ~~~(0x1000000 : Word)) :
    SlotAtPrefix snapshot after (index + 1) index slot := by
  let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
    (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat index)).toBitVec
  let address := snapshot.stateBase + offset
  let original := before.read64 (address + 16)
  have clear (word : Word) : (word &&& ~~~(0x1000000 : Word)) &&& 0x1000000 = 0#64 := by
    rw [BitVec.and_assoc]
    have mask : (~~~(0x1000000 : Word)) &&& 0x1000000 = 0#64 := by decide +kernel
    rw [mask, BitVec.and_zero]
  have space (word : Word) :
      ((word &&& ~~~(0x1000000 : Word)) >>> (16 : Nat)) &&& 255 = (word >>> (16 : Nat)) &&& 255 := by
    rw [BitVec.ushiftRight_and_distrib]
    have mask : ((~~~(0x1000000 : Word)) >>> (16 : Nat)) &&& 255 = 255 := by decide +kernel
    rw [BitVec.and_assoc, mask]
  have flight (word : Word) :
      (word &&& ~~~(0x1000000 : Word)) &&& 0x4000000 = word &&& 0x4000000 := by
    rw [BitVec.and_assoc]
    have mask : (~~~(0x1000000 : Word)) &&& 0x4000000 = 0x4000000 := by decide +kernel
    rw [mask]
  have elicit (word : Word) :
      (word &&& ~~~(0x1000000 : Word)) &&& 0x2000000 = word &&& 0x2000000 := by
    rw [BitVec.and_assoc]
    have mask : (~~~(0x1000000 : Word)) &&& 0x2000000 = 0x2000000 := by decide +kernel
    rw [mask]
  have refs (word : Word) :
      ((word &&& ~~~(0x1000000 : Word)) >>> (32 : Nat)) &&& 255 = (word >>> (32 : Nat)) &&& 255 := by
    rw [BitVec.ushiftRight_and_distrib]
    have mask : ((~~~(0x1000000 : Word)) >>> (32 : Nat)) &&& 255 = 255 := by decide +kernel
    rw [BitVec.and_assoc, mask]
  simp only [SlotAtPrefix, live, Nat.lt_irrefl, false_and, not_false_eq_true, iff_true] at previous
  simp only [SlotAtPrefix, live, Nat.lt_succ_self, true_and, lost, not_true_eq_false, iff_false]
  change after.read64 address = before.read64 address ∧
    after.read64 (address + 8) = before.read64 (address + 8) ∧
    after.read64 (address + 16) = original &&& ~~~(0x1000000 : Word) at fields
  rcases fields with ⟨pn, sent, info⟩
  simpa only [address, offset, original, pn, sent, info, clear, space, flight, elicit, refs,
    not_false_eq_true, not_true_eq_false, ne_eq, eq_self, true_and] using And.intro previous.1 previous.2.2

/-- Standalone ARM64 scanner invariant at its linked count gate. The timer
represents the processed RFC pending minimum, the max-flight accumulator
and the private history cursor represent only newly lost prefix packets,
and ring geometry is held fixed through all removals. -/
structure ScanInvariant (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) : Prop where
  pc : s.pc = addr base 55
  running : s.status = .Running
  image : HasImage base s.mem
  stack : s.sp = snapshot.stack
  indexValue : (value s 24#5).toNat = index
  indexBound : index ≤ snapshot.input.occupied.length
  connection : value s 19#5 = snapshot.connection
  stateBase : value s 27#5 = snapshot.stateBase
  space : (value s 20#5).toNat = snapshot.input.space
  selectedSpace : value s 21#5 = snapshot.selectedSpace
  largest : snapshot.input.largestAcked = some (value s 25#5).toNat
  clock : s.mem.read64 (snapshot.stateBase + 208) = snapshot.now
  nowValue : snapshot.now.toNat = snapshot.input.now
  nowFinite : snapshot.now.toNat < timerNone
  latest : s.mem.read64 (snapshot.connection + 2256) = snapshot.latestRTT
  smooth : s.mem.read64 (snapshot.connection + 2272) = snapshot.smoothRTT
  latestValue : snapshot.latestRTT.toNat = snapshot.input.latestRTT
  smoothValue : snapshot.smoothRTT.toNat = snapshot.input.smoothedRTT
  first : s.mem.read64 (snapshot.connection + 2288) =
    snapshot.input.firstRTT.elim unset (BitVec.ofNat 64)
  firstFinite : ∀ first ∈ snapshot.input.firstRTT, first < timerNone
  delay : value s 22#5 = wordDelay snapshot.latestRTT snapshot.smoothRTT
  cutoff : value s 23#5 = wordCutoff snapshot.now (value s 22#5)
  sendBase : s.mem.read64 (snapshot.connection + 2192) = snapshot.sendBase
  sendCapacity : s.mem.read64 (snapshot.connection + 2200) = snapshot.sendCapacity
  sendHead : s.mem.read64 (snapshot.connection + 2208) = snapshot.sendHead
  sendCount : (s.mem.read64 (snapshot.connection + 2216)).toNat = snapshot.input.occupied.length
  slots : ∀ j slot, snapshot.input.occupied[j]? = some slot → SlotAtPrefix snapshot s.mem index j slot
  timer : (s.mem.read64 (snapshot.selectedSpace + 56)).toNat =
    encodeLossTime (prefixResult snapshot.input index).lossTime
  maximum : (value s 26#5).toNat = latestInFlightLoss (prefixResult snapshot.input index).lost
  historyCursor : s.mem.read64 (s.sp + 128) = snapshot.historyBase +
    BitVec.ofNat 64 (24 * (snapshot.input.history.length - (prefixCursor snapshot.input index).1.length))
  historyCount : (s.mem.read64 (s.sp + 136)).toNat = (prefixCursor snapshot.input index).1.length
  historyLayout : HistoryWords s.mem (s.mem.read64 (s.sp + 128)) (prefixCursor snapshot.input index).1
  historyState :
    let low := (s.mem.read64 (s.sp + 144)).toNat
    let high := (s.mem.read64 (s.sp + 152)).toNat
    let span := (s.mem.read64 (s.sp + 160)).toNat
    match (prefixCursor snapshot.input index).2 with
    | none => low = 0 ∧ high = 0 ∧ span = 0
    | some sweep => low = sweep.earliest ∧ high = sweep.last ∧ span = sweep.best ∧ 0 < sweep.earliest ∧ 0 < sweep.last

theorem scan_slot_classification (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot) :
    let pointer := value s 27#5 + recordOffset s
    let pn := s.mem.read64 pointer
    let sent := s.mem.read64 (pointer + 8)
    let info := s.mem.read64 (pointer + 16)
    (recordEligible info pn (value s 20#5) (value s 25#5) ↔
      ∃ packet, slot.live = some packet ∧
        eligible snapshot.input.space (value s 25#5).toNat packet = true) ∧
    (∀ packet, slot.live = some packet →
      (ThresholdLoss snapshot.now.toNat snapshot.latestRTT.toNat snapshot.smoothRTT.toNat
        (value s 25#5).toNat ⟨0, pn.toNat, sent.toNat, false, false⟩ ↔
      isLost snapshot.input.now (lossDelay snapshot.input.latestRTT snapshot.input.smoothedRTT)
        (value s 25#5).toNat packet = true)) := by
  let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
    (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat index)).toBitVec
  have sameIndex : value s 24#5 = BitVec.ofNat 64 index := by
    apply BitVec.eq_of_toNat_eq
    rw [state.indexValue]
    simp [← state.indexValue]
  have offsetEq : recordOffset s = offset := by
    unfold recordOffset
    rw [state.connection, state.sendBase, state.sendCapacity, state.sendHead, sameIndex]
    rfl
  have slotFields := state.slots index slot slotAt
  simp only [state.stateBase, offsetEq]
  dsimp only [SlotAtPrefix] at slotFields
  change offset.toNat = slot.offset ∧ _ at slotFields
  cases live : slot.live with
  | none =>
    rw [live] at slotFields
    have notLive : ¬ s.mem.read64 (snapshot.stateBase + offset + 16#64) &&& 16777216#64 ≠ 0#64 := slotFields.2
    simp [recordEligible, notLive]
  | some packet =>
    rw [live] at slotFields
    simp only [Nat.lt_irrefl, false_and, not_false_eq_true, iff_true] at slotFields
    obtain ⟨_, liveBit, number, time, space, _⟩ := slotFields
    let info := s.mem.read64 (snapshot.stateBase + offset + 16#64)
    change info &&& 0x1000000 ≠ 0#64 at liveBit
    change (s.mem.read64 (snapshot.stateBase + offset)).toNat = packet.number at number
    change (s.mem.read64 (snapshot.stateBase + offset + 8#64)).toNat = packet.timeSent at time
    change ((info >>> (16 : Nat)) &&& 255).toNat = packet.space at space
    have spaceEq : (info >>> (16 : Nat)) &&& 255 = value s 20#5 ↔ packet.space = snapshot.input.space := by
      rw [← BitVec.toNat_inj, space, state.space]
    constructor
    · change recordEligible info (s.mem.read64 (snapshot.stateBase + offset)) _ _ ↔ _
      simp [recordEligible, eligible, number, beq_iff_eq]
      exact ⟨fun h => ⟨spaceEq.mp h.2.1, h.2.2⟩, fun h => ⟨liveBit, spaceEq.mpr h.1, h.2⟩⟩
    · intro p eq
      have same : packet = p := Option.some.inj eq
      subst p
      simp [ThresholdLoss, isLost, lossDelay, kPacketThreshold, kGranularity,
        number, time, state.nowValue, state.latestValue, state.smoothValue]

theorem scan_slot_fields (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) (packet : Packet)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (live : slot.live = some packet) :
    let pointer := value s 27#5 + recordOffset s
    let info := s.mem.read64 (pointer + 16)
    (s.mem.read64 pointer).toNat = packet.number ∧
    (s.mem.read64 (pointer + 8)).toNat = packet.timeSent ∧
    (info &&& 0x4000000 ≠ 0#64 ↔ packet.inFlight = true) ∧
    (info &&& 0x2000000 ≠ 0#64 ↔ packet.ackEliciting = true) := by
  have fields := state.slots index slot slotAt
  simp only [SlotAtPrefix, live, Nat.lt_irrefl, false_and, not_false_eq_true, iff_true] at fields
  have sameIndex : value s 24#5 = BitVec.ofNat 64 index := by
    apply BitVec.eq_of_toNat_eq
    rw [state.indexValue]
    simp [← state.indexValue]
  simpa only [recordOffset, state.stateBase, state.connection, state.sendBase,
    state.sendHead, state.sendCapacity, sameIndex]
    using And.intro fields.2.2.1 (And.intro fields.2.2.2.1
      (And.intro fields.2.2.2.2.2.1 fields.2.2.2.2.2.2.1))

/-- A scanner slot classified by the RFC as skipped or pending returns the
exact next prefix timer, index and flight maximum in the linked machine. -/
theorem scan_prefix_no_loss (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (aligned : s.spAligned = true) (ready : RingSlotReady base s)
    (timerReadable : s.mem.canRead (snapshot.selectedSpace + 56) 8 = true)
    (timerWritable : s.mem.canWrite (snapshot.selectedSpace + 56) 8 = true)
    (timerCode : Separated base (4 * words.length) (snapshot.selectedSpace + 56) 8)
    (timerApart : Separated (snapshot.selectedSpace + 56) 8 s.sp 176)
    (kept : ∀ packet, slot.live = some packet → clearSlot snapshot.input packet = false) :
    let pointer := value s 27#5 + recordOffset s
    let sent := s.mem.read64 (pointer + 8)
    let info := s.mem.read64 (pointer + 16)
    let eligible := recordEligible info (s.mem.read64 pointer) (value s 20#5) (value s 25#5)
    let scratch := (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s)
    let timer := snapshot.selectedSpace + 56
    let overflow := 2^64 ≤ sent.toNat + (wordDelay snapshot.latestRTT snapshot.smoothRTT).toNat
    let new := retainDeadline snapshot.latestRTT snapshot.smoothRTT (s.mem.read64 timer) sent
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem = (if eligible ∧ ¬ overflow then scratch.write64 timer new else scratch) ∧
      (value t 24#5).toNat = index + 1 ∧
      (t.mem.read64 timer).toNat = encodeLossTime (prefixResult snapshot.input (index + 1)).lossTime ∧
      (value t 26#5).toNat = latestInFlightLoss (prefixResult snapshot.input (index + 1)).lost ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 → value t r = value s r := by
  let pointer := value s 27#5 + recordOffset s
  let sent := s.mem.read64 (pointer + 8)
  let number := s.mem.read64 pointer
  let info := s.mem.read64 (pointer + 16)
  let selected := recordEligible info number (value s 20#5) (value s 25#5)
  let prior := (prefixResult snapshot.input index).lossTime
  obtain ⟨selects, thresholds⟩ := scan_slot_classification base snapshot index s slot state slotAt
  have survives (pick : selected) : ¬ ThresholdLoss snapshot.now.toNat snapshot.latestRTT.toNat
      snapshot.smoothRTT.toNat (value s 25#5).toNat ⟨0, number.toNat, sent.toNat, false, false⟩ := by
    obtain ⟨packet, live, includePacket⟩ := selects.mp pick
    intro lost
    have marked := (thresholds packet live).mp lost
    have excluded := kept packet live
    simp [clearSlot, state.largest, includePacket, marked] at excluded
  obtain ⟨t, events, run, pc, sp, running, image, mem, timer, next, regs⟩ :=
    no_loss_iteration base s snapshot.now snapshot.latestRTT snapshot.smoothRTT state.image
      state.running state.pc aligned ready state.nowFinite (by rw [← state.delay]; exact state.cutoff)
      state.delay (by rwa [state.selectedSpace]) (by rwa [state.selectedSpace])
      (by rwa [state.selectedSpace]) (by rwa [state.selectedSpace])
      prior (by rw [state.selectedSpace]; exact state.timer) survives
  rw [state.selectedSpace] at mem timer
  have noLoss := prefix_no_loss snapshot.input index slot slotAt kept
  refine ⟨t, events, run, pc, sp, running, image, mem, state.indexValue ▸ next, ?_, ?_, regs⟩
  · rw [timer, prefixResult_succ snapshot.input index slot slotAt]
    by_cases pick : selected
    · rw [if_pos pick]
      obtain ⟨packet, live, includePacket⟩ := selects.mp pick
      have pending := kept packet live
      simp [clearSlot, state.largest, includePacket] at pending
      simp [appendSlotResult, state.largest, live, includePacket, pending, prior,
        state.latestValue, state.smoothValue]
      have sentTime := (scan_slot_fields base snapshot index s slot packet state slotAt live).2.1
      rw [show (s.mem.read64 (value s 27#5 + recordOffset s + 8#64)).toNat = _ from sentTime]
    · rw [if_neg pick]
      cases live : slot.live with
      | none => simp [appendSlotResult, state.largest, live, prior]
      | some packet =>
        have excluded : eligible snapshot.input.space (value s 25#5).toNat packet = false := by
          cases e : eligible snapshot.input.space (value s 25#5).toNat packet
          · rfl
          · exact False.elim (pick (selects.mpr ⟨packet, live, e⟩))
        simp [appendSlotResult, state.largest, live, excluded, prior]
  · rw [regs 26#5 (by decide) (by decide) (by decide), state.maximum, noLoss.1]

private theorem shiftFlag (word : Word) (bit : Nat) (fits : bit + 24 < 64)
    (mask : (BitVec.ofNat 64 (2^(bit + 24))) >>> (24 : Nat) = BitVec.ofNat 64 (2^bit)) :
    (word >>> (24 : Nat)) &&& BitVec.ofNat 64 (2^bit) ≠ 0#64 ↔
      word &&& BitVec.ofNat 64 (2^(bit + 24)) ≠ 0#64 := by
  let low := BitVec.ofNat 64 (2^bit)
  let high := BitVec.ofNat 64 (2^(bit + 24))
  have shifted : (word &&& high) >>> (24 : Nat) = (word >>> (24 : Nat)) &&& low := by
    rw [BitVec.ushiftRight_and_distrib, show high >>> (24 : Nat) = low from mask]
  rw [← shifted]
  constructor
  · intro notZero zero
    apply notZero
    rw [zero]
    decide
  · intro notZero zero
    apply notZero
    have marked := congrArg (fun v : Word => v.getLsbD bit) zero
    have highBit (i : Nat) : high.getLsbD i = decide (bit + 24 = i) := by
      change (BitVec.ofNat 64 (2^(bit + 24))).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      by_cases found : bit + 24 = i
      · subst i; simp [fits]
      · simp [found]
    change ((word &&& high) >>> (24 : Nat)).getLsbD bit = (0#64).getLsbD bit at marked
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, highBit] at marked
    simp [Nat.add_comm bit 24] at marked
    apply BitVec.eq_of_getLsbD_eq
    intro i
    rw [BitVec.getLsbD_and, highBit]
    by_cases found : bit + 24 = i
    · subst i
      simpa [show 24 + bit < 64 by omega, Nat.add_comm bit 24] using marked
    · simp [found]

/-- The exact lost iteration retires the selected slot and computes the
next loss-prefix flight maximum. The retirement leaf is the explicit call premise. -/
theorem scan_prefix_lost (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) (packet : Packet) (writes : Word → Prop)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (live : slot.live = some packet) (lost : clearSlot snapshot.input packet = true)
    (aligned : s.spAligned = true) (ready : RingSlotReady base s)
    (firstReadable : s.mem.canRead (snapshot.connection + 2288) 8 = true)
    (historyApart : Separated (s.mem.read64 (s.sp + 128))
      (24 * (prefixCursor snapshot.input index).1.length) s.sp 176)
    (sweep : SweepOwned base s (prefixCursor snapshot.input index).1 (prefixCursor snapshot.input index).2
      (s.mem.read64 (value s 27#5 + recordOffset s + 8)))
    (removeReady : ∀ a : State, a.pc = addr base 127 → a.sp = s.sp →
      a.mem = lostScratch (slotScratchInput s) (prefixCursor snapshot.input index).1
        (prefixCursor snapshot.input index).2 → a.status = .Running →
      value a 0#5 = value s 27#5 + recordOffset s → value a 19#5 = snapshot.connection →
      value a 27#5 = snapshot.stateBase → LostRemovalPremise base writes a) :
    let pointer := value s 27#5 + recordOffset s
    let beforeRemove := lostScratch (slotScratchInput s) (prefixCursor snapshot.input index).1
      (prefixCursor snapshot.input index).2
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem.read64 (pointer + 16) = beforeRemove.read64 (pointer + 16) &&& ~~~(0x1000000 : Word) ∧
      (∀ address, ¬ writes address → t.mem.cells address = beforeRemove.cells address) ∧
      (value t 24#5).toNat = index + 1 ∧
      (value t 26#5).toNat = latestInFlightLoss (prefixResult snapshot.input (index + 1)).lost ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 24#5 → r ≠ 26#5 → value t r = value s r := by
  obtain ⟨selects, thresholds⟩ := scan_slot_classification base snapshot index s slot state slotAt
  have facts := Bool.and_eq_true_iff.mp (by simpa [clearSlot, state.largest] using lost)
  have selected := selects.mpr ⟨packet, live, facts.1⟩
  have isLost := (thresholds packet live).mpr facts.2
  obtain ⟨t, events, run, pc, sp, running, image, retired, byteFrame, maximum, next, regs⟩ :=
    lost_iteration base s snapshot.now snapshot.latestRTT snapshot.smoothRTT
      (prefixCursor snapshot.input index).1 (prefixCursor snapshot.input index).2 writes
      state.image state.running state.pc aligned ready state.nowFinite (by rw [← state.delay]; exact state.cutoff)
      (by rwa [state.connection]) historyApart sweep selected isLost
      (fun a call stack memory live pointer conn baseValue =>
        removeReady a call stack memory live pointer (conn.trans state.connection) (baseValue.trans state.stateBase))
  refine ⟨t, events, run, pc, sp, running, image, retired, byteFrame, state.indexValue ▸ next, ?_, regs⟩
  have fields := scan_slot_fields base snapshot index s slot packet state slotAt live
  let info := s.mem.read64 (value s 27#5 + recordOffset s + 16)
  have shiftMask : ((info >>> (24 : Nat)) &&& 4 ≠ 0#64) ↔ info &&& 0x4000000 ≠ 0#64 :=
    shiftFlag info 2 (by decide) (by decide)
  rw [prefix_lost snapshot.input index slot packet slotAt live lost |>.2.2.1, maximum,
    fields.2.1, state.maximum]
  change (if (info >>> (24 : Nat)) &&& 4 ≠ 0#64 then _ else _) = _
  have flight : (info >>> (24 : Nat)) &&& 4 ≠ 0#64 ↔ packet.inFlight = true :=
    shiftMask.trans fields.2.2.1
  by_cases inFlight : packet.inFlight = true
  · rw [if_pos (flight.mpr inFlight), if_pos inFlight, Nat.max_comm]
  · rw [if_neg (fun h => inFlight (flight.mp h)), if_neg inFlight]

/-- Words read by the scanner are separated from its two lookup words and
the timer word. The timer is handled by the RFC pending-minimum transition. -/
def ScanWordApart (snapshot : ScanSnapshot) (address : Word) : Prop :=
  Separated address 8 (snapshot.stack + 96) 8 ∧
  Separated address 8 (snapshot.stack + 104) 8 ∧
  Separated address 8 (snapshot.selectedSpace + 56) 8

structure ScanReadFrame (snapshot : ScanSnapshot) (s : State) (rows : List HistoryEntry) : Prop where
  clock : ScanWordApart snapshot (snapshot.stateBase + 208)
  connection : ∀ off : Nat, off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288] →
    ScanWordApart snapshot (snapshot.connection + BitVec.ofNat 64 off)
  slots : ∀ j : Nat, j < snapshot.input.occupied.length →
    ∀ off : Nat, off ∈ [0, 8, 16] →
      let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
        (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
      ScanWordApart snapshot (snapshot.stateBase + offset + BitVec.ofNat 64 off)
  privateHistory : ∀ off : Nat, off ∈ [128, 136, 144, 152, 160] →
    ScanWordApart snapshot (snapshot.stack + BitVec.ofNat 64 off)
  history : ∀ offset : Nat, offset + 8 ≤ 24 * rows.length →
    ScanWordApart snapshot (s.mem.read64 (snapshot.stack + 128) + BitVec.ofNat 64 offset)

private theorem historyStable (before after : Memory) (cursor : Word) (rows : List HistoryEntry)
    (stable : ∀ off : Nat, off + 8 ≤ 24 * rows.length →
      let address := cursor + BitVec.ofNat 64 off
      after.read64 address = before.read64 address ∧ after.canRead address 8 = before.canRead address 8)
    (layout : HistoryWords before cursor rows) : HistoryWords after cursor rows := by
  induction rows generalizing cursor with
  | nil => trivial
  | cons row rest ih =>
    have time := stable 8 (by simp [List.length_cons, Nat.mul_succ])
    have info := stable 16 (by simp [List.length_cons, Nat.mul_succ])
    obtain ⟨timeRead, infoRead, timeWord, infoWord, restLayout⟩ := layout
    refine ⟨time.2.trans timeRead, info.2.trans infoRead, ?_, ?_, ?_⟩
    · rw [show after.read64 (cursor + 8) = _ from time.1]; exact timeWord
    · rw [show after.read64 (cursor + 16) = _ from info.1]; exact infoWord
    · apply ih _ _ restLayout
      intro off fit
      have addrEq : cursor + 24 + BitVec.ofNat 64 off = cursor + BitVec.ofNat 64 (24 + off) := by
        change cursor + BitVec.ofNat 64 24 + BitVec.ofNat 64 off = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [addrEq]
      exact stable (24 + off) (by simp [List.length_cons, Nat.mul_succ]; omega)

theorem scan_prefix_no_loss_preserved (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (aligned : s.spAligned = true) (ready : RingSlotReady base s)
    (timerReadable : s.mem.canRead (snapshot.selectedSpace + 56) 8 = true)
    (timerWritable : s.mem.canWrite (snapshot.selectedSpace + 56) 8 = true)
    (timerCode : Separated base (4 * words.length) (snapshot.selectedSpace + 56) 8)
    (timerApart : Separated (snapshot.selectedSpace + 56) 8 s.sp 176)
    (frame : ScanReadFrame snapshot s (prefixCursor snapshot.input index).1)
    (kept : ∀ packet, slot.live = some packet → clearSlot snapshot.input packet = false) :
    ∃ t events, Fetched (program base) s events t ∧ ScanInvariant base snapshot (index + 1) t := by
  obtain ⟨t, events, run, pc, stack, running, image, mem, next, timer, maximum, regs⟩ :=
    scan_prefix_no_loss base snapshot index s slot state slotAt aligned ready
      timerReadable timerWritable timerCode timerApart kept
  have stable (address : Word) (apart : ScanWordApart snapshot address) :
      t.mem.read64 address = s.mem.read64 address ∧ t.mem.canRead address 8 = s.mem.canRead address 8 := by
    obtain ⟨first, second, selected⟩ := apart
    rw [← state.stack] at first second
    let a := s.mem.write64 (s.sp + 96) (value s 24#5)
    let b := a.write64 (s.sp + 104) (recordOffset s)
    have sa := wordStable s.mem (s.sp + 96) address (value s 24#5) first
    have sb := wordStable a (s.sp + 104) address (recordOffset s) second
    have scratch : b.read64 address = s.mem.read64 address ∧
        b.canRead address 8 = s.mem.canRead address 8 := ⟨sb.2.2.trans sa.2.2, sb.1.trans sa.1⟩
    rw [mem]
    split
    · obtain ⟨readable, _, word⟩ := wordStable b (snapshot.selectedSpace + 56) address _ selected
      exact ⟨word.trans scratch.1, readable.trans scratch.2⟩
    · exact scratch
  have connWord (off : Nat) (valid : off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288]) :
      t.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) =
        s.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) :=
    (stable _ (frame.connection off valid)).1
  have localWord (off : Nat) (valid : off ∈ [128, 136, 144, 152, 160]) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 off) = s.mem.read64 (s.sp + BitVec.ofNat 64 off) := by
    rw [stack, state.stack]
    exact (stable _ (frame.privateHistory off valid)).1
  have cursor := (prefix_no_loss snapshot.input index slot slotAt kept).2
  have tLayout : HistoryWords t.mem (t.mem.read64 (t.sp + 128)) (prefixCursor snapshot.input (index + 1)).1 := by
    rw [cursor, show t.mem.read64 (t.sp + 128) = s.mem.read64 (s.sp + 128) from localWord 128 (by decide)]
    apply historyStable s.mem t.mem _ _ _ state.historyLayout
    intro off valid
    simpa only [state.stack] using stable _ (frame.history off valid)
  refine ⟨t, events, run, {
    pc := pc
    running := running
    image := image
    stack := stack.trans state.stack
    indexValue := next
    indexBound := Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp slotAt).choose
    connection := (regs 19#5 (by decide) (by decide) (by decide)).trans state.connection
    stateBase := (regs 27#5 (by decide) (by decide) (by decide)).trans state.stateBase
    space := congrArg BitVec.toNat (regs 20#5 (by decide) (by decide) (by decide)) |>.trans state.space
    selectedSpace := (regs 21#5 (by decide) (by decide) (by decide)).trans state.selectedSpace
    largest := by rw [regs 25#5 (by decide) (by decide) (by decide)]; exact state.largest
    clock := (stable _ frame.clock).1.trans state.clock
    nowValue := state.nowValue
    nowFinite := state.nowFinite
    latest := (connWord 2256 (by decide)).trans state.latest
    smooth := (connWord 2272 (by decide)).trans state.smooth
    latestValue := state.latestValue
    smoothValue := state.smoothValue
    first := (connWord 2288 (by decide)).trans state.first
    firstFinite := state.firstFinite
    delay := (regs 22#5 (by decide) (by decide) (by decide)).trans state.delay
    cutoff := by rw [regs 23#5 (by decide) (by decide) (by decide), regs 22#5 (by decide) (by decide) (by decide)]; exact state.cutoff
    sendBase := (connWord 2192 (by decide)).trans state.sendBase
    sendCapacity := (connWord 2200 (by decide)).trans state.sendCapacity
    sendHead := (connWord 2208 (by decide)).trans state.sendHead
    sendCount := congrArg BitVec.toNat (connWord 2216 (by decide)) |>.trans state.sendCount
    slots := ?_
    timer := timer
    maximum := maximum
    historyCursor := by rw [cursor]; exact (localWord 128 (by decide)).trans state.historyCursor
    historyCount := by rw [cursor]; exact (congrArg BitVec.toNat (localWord 136 (by decide))).trans state.historyCount
    historyLayout := tLayout
    historyState := ?_
  }⟩
  · intro j item atSlot
    have valid := (List.getElem?_eq_some_iff.mp atSlot).choose
    have same : SlotAtPrefix snapshot t.mem (index + 1) j item ↔
        SlotAtPrefix snapshot s.mem (index + 1) j item := by
      have pn := (stable _ (frame.slots j valid 0 (by decide))).1
      simp only [BitVec.add_zero] at pn
      have sent := (stable _ (frame.slots j valid 8 (by decide))).1
      have info := (stable _ (frame.slots j valid 16 (by decide))).1
      unfold SlotAtPrefix
      dsimp only
      cases item.live <;> simp only [pn,
        show t.mem.read64 (_ + 8) = _ from sent, show t.mem.read64 (_ + 16) = _ from info] <;> exact Iff.rfl
    apply same.mpr
    by_cases equal : j = index
    · subst j
      have equalSlot : slot = item := Option.some.inj (slotAt.symm.trans atSlot)
      subst item
      exact (slot_prefix_succ_kept snapshot s.mem index slot kept).mpr (state.slots index slot slotAt)
    · exact (slot_prefix_succ_other snapshot s.mem index j item equal).mpr (state.slots j item atSlot)
  · rw [cursor]
    dsimp only
    rw [show t.mem.read64 (t.sp + 144) = _ from localWord 144 (by decide),
      show t.mem.read64 (t.sp + 152) = _ from localWord 152 (by decide),
      show t.mem.read64 (t.sp + 160) = _ from localWord 160 (by decide)]
    exact state.historyState

private def lookupScratch (s : State) : Memory :=
  (s.mem.write64 (s.sp + 96) (value s 24#5)).write64 (s.sp + 104) (recordOffset s)

private def lostHistoryMemory (snapshot : ScanSnapshot) (index : Nat) (s : State) (packet : Packet) : Memory :=
  let m := lookupScratch s
  let old := prefixCursor snapshot.input index
  let cutoff := fun row : HistoryEntry => decide (row.timeSent < packet.timeSent)
  let updated := cursorStep old packet.timeSent
  if packet.ackEliciting && snapshot.input.firstRTT.any (· < packet.timeSent) then
    let cursor := s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 (24 * (old.1.takeWhile cutoff).length)
    let count := BitVec.ofNat 64 updated.1.length
    let memory := (m.write64 (s.sp + 128) cursor).write64 (s.sp + 136) count
    match updated.2 with
    | none => memory
    | some span => ((memory.write64 (s.sp + 144) (BitVec.ofNat 64 span.earliest)).write64
        (s.sp + 152) (BitVec.ofNat 64 span.last)).write64 (s.sp + 160) (BitVec.ofNat 64 span.best)
  else m

private theorem lookup_stable (snapshot : ScanSnapshot) (s : State) (address : Word)
    (stack : s.sp = snapshot.stack) (apart : ScanWordApart snapshot address) :
    (lookupScratch s).read64 address = s.mem.read64 address := by
  obtain ⟨first, second, _⟩ := apart
  rw [← stack] at first second
  exact (wordStable _ _ _ _ second).2.2.trans (wordStable _ _ _ _ first).2.2

/-- Rewrite the machine's lost-slot scratch patch using only the RFC endpoint
qualification and cursor state at the current logical prefix. -/
private theorem lost_history_memory (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) (packet : Packet)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (live : slot.live = some packet)
    (frame : ScanReadFrame snapshot s (prefixCursor snapshot.input index).1) :
    lostScratch (slotScratchInput s) (prefixCursor snapshot.input index).1
      (prefixCursor snapshot.input index).2 = lostHistoryMemory snapshot index s packet := by
  let info := s.mem.read64 (value s 27#5 + recordOffset s + 16)
  let current := s.mem.read64 (value s 27#5 + recordOffset s + 8)
  let a := slotScratchInput s
  have aMem : a.mem = lookupScratch s := rfl
  have aStack : a.sp = s.sp := rfl
  have aInfo : value a 9#5 = info := by
    simp [a, info, slotScratchInput, set, value, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have aSent : value a 11#5 = current := by
    simp [a, current, slotScratchInput, set, value, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have aConn : value a 19#5 = snapshot.connection := by
    simpa [a, slotScratchInput, set, value, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using state.connection
  have first : a.mem.read64 (snapshot.connection + 2288) =
      snapshot.input.firstRTT.elim unset (BitVec.ofNat 64) :=
    (lookup_stable snapshot s _ state.stack (frame.connection 2288 (by decide))).trans state.first
  have cursor : a.mem.read64 (a.sp + 128) = s.mem.read64 (s.sp + 128) := by
    rw [aMem, aStack, state.stack]
    exact lookup_stable snapshot s _ state.stack (frame.privateHistory 128 (by decide))
  have fields := scan_slot_fields base snapshot index s slot packet state slotAt live
  have sent : current.toNat = packet.timeSent := fields.2.1
  have elicit : lostElicit a ↔ packet.ackEliciting = true := by
    rw [lostElicit, aInfo]
    exact (shiftFlag info 1 (by decide) (by decide)).trans fields.2.2.2
  have sample : (a.mem.read64 (value a 19#5 + 2288)).toNat < current.toNat ↔
      snapshot.input.firstRTT.any (· < packet.timeSent) = true := by
    rw [aConn, first]
    cases found : snapshot.input.firstRTT with
    | none =>
      have bound := current.isLt
      simp [unset]
      omega
    | some tick =>
      have finite : tick < timerNone := state.firstFinite tick (by simp [found])
      change (BitVec.ofNat 64 tick).toNat < current.toNat ↔ _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tick < 2^64 from by unfold timerNone at finite; omega)]
      simp [sent]
  have admitted : (lostElicit a ∧ (a.mem.read64 (value a 19#5 + 2288)).toNat < current.toNat) ↔
      (packet.ackEliciting && snapshot.input.firstRTT.any (· < packet.timeSent)) = true := by
    rw [Bool.and_eq_true_iff, elicit, sample]
  simp only [lostScratch, lostHistoryMemory, show value (slotScratchInput s) 11#5 = current from aSent,
    sent,
    show (slotScratchInput s).sp = s.sp from aStack, show (slotScratchInput s).mem = lookupScratch s from aMem]
  by_cases qualified : (packet.ackEliciting && snapshot.input.firstRTT.any (· < packet.timeSent)) = true
  · have actual := admitted.mpr qualified
    have patch : lostElicit (slotScratchInput s) ∧
        ((lookupScratch s).read64 (value (slotScratchInput s) 19#5 + 2288)).toNat < packet.timeSent := by
      simpa only [aMem, sent] using actual
    rw [if_pos qualified, if_pos patch, show (lookupScratch s).read64 (s.sp + 128) = _ from cursor]
    cases prefixCursor snapshot.input index <;> rfl
  · have actual : ¬ (lostElicit a ∧ (a.mem.read64 (value a 19#5 + 2288)).toNat < current.toNat) :=
      fun h => qualified (admitted.mp h)
    have patch : ¬ (lostElicit (slotScratchInput s) ∧
        ((lookupScratch s).read64 (value (slotScratchInput s) 19#5 + 2288)).toNat < packet.timeSent) := by
      simpa only [aMem, sent] using actual
    rw [if_neg qualified, if_neg patch]

private theorem cursorStep_length (initial : List HistoryEntry × Option SpanSweep) (time : Nat) :
    (cursorStep initial time).1.length +
      (initial.1.takeWhile (fun p => decide (p.timeSent < time))).length = initial.1.length := by
  let p := fun row : HistoryEntry => decide (row.timeSent < time)
  have reconstructed : initial.1.takeWhile p ++ initial.1.dropWhile p = initial.1 :=
    List.takeWhile_append_dropWhile
  have all := congrArg List.length reconstructed
  change (initial.1.dropWhile p).length + (initial.1.takeWhile p).length = _
  rwa [List.length_append, Nat.add_comm] at all

theorem prefix_cursor_length_le (input : Expected.Input) (index : Nat) :
    (prefixCursor input index).1.length ≤ input.history.length := by
  have foldLength (endpoints : List Nat) (initial : List HistoryEntry × Option SpanSweep) :
      (endpoints.foldl cursorStep initial).1.length ≤ initial.1.length := by
    induction endpoints generalizing initial with
    | nil => exact Nat.le_refl _
    | cons endpoint rest ih =>
      have bound := cursorStep_length initial endpoint
      exact Nat.le_trans (ih (cursorStep initial endpoint)) (by omega)
  unfold prefixCursor
  split
  · exact Nat.le_refl _
  · apply foldLength

private theorem historyWords_dropWhile (m : Memory) (cursor : Word) (rows : List HistoryEntry)
    (p : HistoryEntry → Bool) (layout : HistoryWords m cursor rows) :
    HistoryWords m (cursor + BitVec.ofNat 64 (24 * (rows.takeWhile p).length)) (rows.dropWhile p) := by
  induction rows generalizing cursor with
  | nil => trivial
  | cons row rest ih =>
    cases selected : p row with
    | false => simpa [List.takeWhile_cons, List.dropWhile_cons, selected] using layout
    | true =>
      have next := ih (cursor + 24) layout.2.2.2.2
      have advance (n : Nat) : cursor + 24 + BitVec.ofNat 64 (24 * n) =
          cursor + BitVec.ofNat 64 (24 * (n + 1)) := by
        change cursor + BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * n) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [advance] at next
      simpa [List.takeWhile_cons, List.dropWhile_cons, selected] using next

private def outsideWrites (writes : Word → Prop) (address : Word) : Prop :=
  ∀ off : Nat, off < 8 → ¬ writes (address + BitVec.ofNat 64 off)

private theorem addressedWordUnchanged (before after : Memory) (address : Word) (writes : Word → Prop)
    (frame : ∀ a, ¬ writes a → after.cells a = before.cells a)
    (outside : outsideWrites writes address) :
    after.read64 address = before.read64 address ∧ after.canRead address 8 = before.canRead address 8 := by
  have cells (i : Nat) (hi : i < 8) := frame _ (outside i hi)
  have ⟨perm, lazy⟩ := stableAll address 8 cells
  constructor
  · simp only [Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
      cells 6 (by decide), cells 7 (by decide)]
  · simp only [Memory.canRead, perm, lazy]

private theorem outsideStackWord (sp address : Word) (off : Nat)
    (apart : Separated address 8 sp 176) (fit : off + 8 ≤ 176) :
    Separated address 8 (sp + BitVec.ofNat 64 off) 8 := by
  intro i hi j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart i hi _ (by omega)

private theorem lostHistoryOutsideStack (snapshot : ScanSnapshot) (index : Nat) (s : State) (packet : Packet)
    (address : Word) (apart : Separated address 8 s.sp 176) :
    (lostHistoryMemory snapshot index s packet).read64 address = s.mem.read64 address ∧
      (lostHistoryMemory snapshot index s packet).canRead address 8 = s.mem.canRead address 8 := by
  have append (m : Memory) (off : Nat) (datum : Word) (fit : off + 8 ≤ 176)
      (ind : m.read64 address = s.mem.read64 address ∧ m.canRead address 8 = s.mem.canRead address 8) :
      (m.write64 (s.sp + BitVec.ofNat 64 off) datum).read64 address = s.mem.read64 address ∧
      (m.write64 (s.sp + BitVec.ofNat 64 off) datum).canRead address 8 = s.mem.canRead address 8 := by
    obtain ⟨read, _, value⟩ := wordStable m _ address datum (outsideStackWord s.sp address off apart fit)
    exact ⟨value.trans ind.1, read.trans ind.2⟩
  have initial : (lookupScratch s).read64 address = s.mem.read64 address ∧
      (lookupScratch s).canRead address 8 = s.mem.canRead address 8 :=
    append _ 104 _ (by decide) (append _ 96 _ (by decide) ⟨rfl, rfl⟩)
  unfold lostHistoryMemory
  dsimp only
  split
  · split
    · exact append _ 136 _ (by decide) (append _ 128 _ (by decide) initial)
    · exact append _ 160 _ (by decide) (append _ 152 _ (by decide) (append _ 144 _ (by decide)
        (append _ 136 _ (by decide) (append _ 128 _ (by decide) initial))))
  · exact initial

/-- The linked leaf may update accounting and frame references. These
requirements keep those writes apart from the still-owned detector words. -/
structure LostScanReadFrame (snapshot : ScanSnapshot) (s : State) (rows : List HistoryEntry)
    (index : Nat) (writes : Word → Prop) : Prop where
  clock : Separated (snapshot.stateBase + 208) 8 s.sp 176 ∧ outsideWrites writes (snapshot.stateBase + 208)
  connection : ∀ off : Nat, off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288] →
    let address := snapshot.connection + BitVec.ofNat 64 off
    Separated address 8 s.sp 176 ∧ outsideWrites writes address
  slots : ∀ j : Nat, j < snapshot.input.occupied.length →
    ∀ off : Nat, off ∈ [0, 8, 16] →
      let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
        (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
      let address := snapshot.stateBase + offset + BitVec.ofNat 64 off
      Separated address 8 s.sp 176 ∧ ((j ≠ index ∨ off ≠ 16) → outsideWrites writes address)
  timer : Separated (snapshot.selectedSpace + 56) 8 s.sp 176 ∧ outsideWrites writes (snapshot.selectedSpace + 56)
  privateHistory : ∀ off : Nat, off ∈ [128, 136, 144, 152, 160] →
    outsideWrites writes (s.sp + BitVec.ofNat 64 off)
  history : ∀ off : Nat, off + 8 ≤ 24 * rows.length →
    let address := s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 off
    Separated address 8 s.sp 176 ∧ outsideWrites writes address

private theorem localFramePatchRead (m : Memory) (sp : Word) (a b : Nat) (x : Word)
    (aFit : a + 8 ≤ 176) (bFit : b + 8 ≤ 176) (apart : a + 8 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 (sp + BitVec.ofNat 64 b) x).read64 (sp + BitVec.ofNat 64 a) =
      m.read64 (sp + BitVec.ofNat 64 a) :=
  (wordStable m _ _ x (frameWordsSeparated sp a b aFit bFit apart)).2.2

private theorem historyPatchWords (m : Memory) (sp cursor length low high span : Word) :
    let patched := ((((m.write64 (sp + 128) cursor).write64 (sp + 136) length).write64
      (sp + 144) low).write64 (sp + 152) high).write64 (sp + 160) span
    patched.read64 (sp + 128) = cursor ∧ patched.read64 (sp + 136) = length ∧
    patched.read64 (sp + 144) = low ∧ patched.read64 (sp + 152) = high ∧
    patched.read64 (sp + 160) = span := by
  change let patched := ((((m.write64 (sp + BitVec.ofNat 64 128) cursor).write64
    (sp + BitVec.ofNat 64 136) length).write64 (sp + BitVec.ofNat 64 144) low).write64
    (sp + BitVec.ofNat 64 152) high).write64 (sp + BitVec.ofNat 64 160) span
    patched.read64 (sp + BitVec.ofNat 64 128) = cursor ∧ patched.read64 (sp + BitVec.ofNat 64 136) = length ∧
    patched.read64 (sp + BitVec.ofNat 64 144) = low ∧ patched.read64 (sp + BitVec.ofNat 64 152) = high ∧
    patched.read64 (sp + BitVec.ofNat 64 160) = span
  dsimp only
  simp (disch := decide) only [word_roundtrip, localFramePatchRead, and_self]

private theorem cursorStep_some (before : List HistoryEntry × Option SpanSweep) (time : Nat) :
    ∃ span, (cursorStep before time).2 = some span := by
  exact ⟨_, rfl⟩

private theorem cursor_step_fits (rows : List HistoryEntry) (old : Option SpanSweep) (time : Nat)
    (positive : 0 < time) (finite : time < 2^64)
    (previous : ∀ span ∈ old, 0 < span.earliest ∧
      span.earliest < 2^64 ∧ span.last < 2^64 ∧ span.best < 2^64)
    (previousLast : ∀ span ∈ old, 0 < span.last) :
    ∀ span ∈ (cursorStep (rows, old) time).2, 0 < span.earliest ∧
      span.earliest < 2^64 ∧ span.last < 2^64 ∧ span.best < 2^64 := by
  cases old with
  | none =>
    intro span included
    have same : (⟨time, time, 0⟩ : SpanSweep) = span := Option.some.inj included
    subst span
    exact ⟨positive, finite, finite, by change 0 < 2^64; decide⟩
  | some old =>
    have oldFits := previous old (by simp)
    have oldLast := previousLast old (by simp)
    intro span included
    unfold cursorStep at included
    have actual := Option.some.inj included
    subst span
    dsimp only
    split <;> (try split) <;> simp_all [Nat.max_lt] <;> omega

private theorem lost_prefix_history (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) (packet : Packet)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (live : slot.live = some packet) (lost : clearSlot snapshot.input packet = true)
    (frame : ScanReadFrame snapshot s (prefixCursor snapshot.input index).1) :
    let mem := lostHistoryMemory snapshot index s packet
    let remaining := prefixCursor snapshot.input (index + 1)
    mem.read64 (s.sp + 128) = snapshot.historyBase +
      BitVec.ofNat 64 (24 * (snapshot.input.history.length - remaining.1.length)) ∧
    (mem.read64 (s.sp + 136)).toNat = remaining.1.length ∧
    (let low := (mem.read64 (s.sp + 144)).toNat
     let high := (mem.read64 (s.sp + 152)).toNat
     let span := (mem.read64 (s.sp + 160)).toNat
     match remaining.2 with
     | none => low = 0 ∧ high = 0 ∧ span = 0
     | some sweep => low = sweep.earliest ∧ high = sweep.last ∧ span = sweep.best ∧
        0 < sweep.earliest ∧ 0 < sweep.last) := by
  have update := (prefix_lost snapshot.input index slot packet slotAt live lost).2.2.2
  rw [update]
  have stability (off : Nat) (valid : off ∈ [128, 136, 144, 152, 160]) :
      (lookupScratch s).read64 (s.sp + BitVec.ofNat 64 off) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 off) := by
    apply lookup_stable snapshot s _ state.stack
    rw [state.stack]
    exact frame.privateHistory off valid
  let before := prefixCursor snapshot.input index
  let qualifier := packet.ackEliciting && snapshot.input.firstRTT.any (· < packet.timeSent)
  by_cases qualified : qualifier = true
  · have words := scan_slot_fields base snapshot index s slot packet state slotAt live
    have finite : packet.timeSent < 2^64 := words.2.1 ▸ (s.mem.read64 _).isLt
    have positive : 0 < packet.timeSent := by
      have first := (Bool.and_eq_true_iff.mp qualified).2
      cases h : snapshot.input.firstRTT with
      | none => simp [h] at first
      | some tick => simp [h] at first; omega
    obtain ⟨span, spanEq⟩ := cursorStep_some before packet.timeSent
    have prior : ∀ span ∈ before.2, 0 < span.earliest ∧
        span.earliest < 2^64 ∧ span.last < 2^64 ∧ span.best < 2^64 ∧ 0 < span.last := by
      intro old includes
      have encoded := state.historyState
      change (match before.2 with | none => _ | some _ => _) at encoded
      have contained : before.2 = some old := includes
      rw [contained] at encoded
      exact ⟨encoded.2.2.2.1, encoded.1 ▸ (s.mem.read64 _).isLt, encoded.2.1 ▸ (s.mem.read64 _).isLt,
        encoded.2.2.1 ▸ (s.mem.read64 _).isLt, encoded.2.2.2.2⟩
    have newFits := cursor_step_fits before.1 before.2 packet.timeSent positive finite
      (fun old h => ⟨(prior old h).1, (prior old h).2.1, (prior old h).2.2.1, (prior old h).2.2.2.1⟩)
      (fun old h => (prior old h).2.2.2.2) span (by rw [show (before.1, before.2) = before by cases before <;> rfl]; exact spanEq)
    have lastTime : span.last = packet.timeSent := by
      have actual := Option.some.inj (show some _ = some span from spanEq)
      rw [← actual]
      split <;> rfl
    have cursorMath := cursorStep_length before packet.timeSent
    have olderBound := prefix_cursor_length_le snapshot.input index
    have countBound : (cursorStep before packet.timeSent).1.length < 2^64 := by
      have wordBound := (s.mem.read64 (s.sp + 136)).isLt
      have beforeLen : (s.mem.read64 (s.sp + 136)).toNat = before.1.length := state.historyCount
      omega
    dsimp only
    rw [if_pos qualified]
    unfold lostHistoryMemory
    dsimp only
    rw [if_pos qualified, spanEq]
    obtain ⟨position, count, low, high, best⟩ := historyPatchWords (lookupScratch s) s.sp
      (s.mem.read64 (s.sp + 128) + BitVec.ofNat 64
        (24 * (before.1.takeWhile (fun row => decide (row.timeSent < packet.timeSent))).length))
      (BitVec.ofNat 64 (cursorStep before packet.timeSent).1.length)
      (BitVec.ofNat 64 span.earliest) (BitVec.ofNat 64 span.last) (BitVec.ofNat 64 span.best)
    refine ⟨?_, ?_, ?_⟩
    · rw [position, state.historyCursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      have lengthEq : snapshot.input.history.length - (cursorStep before packet.timeSent).1.length =
          (snapshot.input.history.length - before.1.length) +
            (before.1.takeWhile (fun row => decide (row.timeSent < packet.timeSent))).length := by
        change before.1.length ≤ snapshot.input.history.length at olderBound
        omega
      rw [lengthEq, Nat.mul_add]
    · rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]
    · rw [low, high, best]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt newFits.2.1, Nat.mod_eq_of_lt newFits.2.2.1,
        Nat.mod_eq_of_lt newFits.2.2.2, true_and]
      exact ⟨newFits.1, lastTime ▸ positive⟩
  · dsimp only
    rw [if_neg qualified]
    unfold lostHistoryMemory
    dsimp only
    rw [if_neg qualified]
    refine ⟨(stability 128 (by decide)).trans state.historyCursor,
      (congrArg BitVec.toNat (stability 136 (by decide))).trans state.historyCount, ?_⟩
    rw [show (lookupScratch s).read64 (s.sp + 144) = _ from stability 144 (by decide),
      show (lookupScratch s).read64 (s.sp + 152) = _ from stability 152 (by decide),
      show (lookupScratch s).read64 (s.sp + 160) = _ from stability 160 (by decide)]
    exact state.historyState

set_option maxHeartbeats 2000000 in
theorem scan_prefix_lost_preserved (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) (packet : Packet) (writes : Word → Prop)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (live : slot.live = some packet) (lost : clearSlot snapshot.input packet = true)
    (aligned : s.spAligned = true) (ready : RingSlotReady base s)
    (firstReadable : s.mem.canRead (snapshot.connection + 2288) 8 = true)
    (historyApart : Separated (s.mem.read64 (s.sp + 128))
      (24 * (prefixCursor snapshot.input index).1.length) s.sp 176)
    (sweep : SweepOwned base s (prefixCursor snapshot.input index).1 (prefixCursor snapshot.input index).2
      (s.mem.read64 (value s 27#5 + recordOffset s + 8)))
    (readFrame : ScanReadFrame snapshot s (prefixCursor snapshot.input index).1)
    (lossFrame : LostScanReadFrame snapshot s (prefixCursor snapshot.input index).1 index writes)
    (removeReady : ∀ a : State, a.pc = addr base 127 → a.sp = s.sp →
      a.mem = lostScratch (slotScratchInput s) (prefixCursor snapshot.input index).1
        (prefixCursor snapshot.input index).2 → a.status = .Running →
      value a 0#5 = value s 27#5 + recordOffset s → value a 19#5 = snapshot.connection →
      value a 27#5 = snapshot.stateBase → LostRemovalPremise base writes a) :
    ∃ t events, Fetched (program base) s events t ∧ ScanInvariant base snapshot (index + 1) t := by
  obtain ⟨t, events, run, pc, stack, running, image, retired, cells, next, maximum, regs⟩ :=
    scan_prefix_lost base snapshot index s slot packet writes state slotAt live lost aligned ready
      firstReadable historyApart sweep removeReady
  let before := prefixCursor snapshot.input index
  let patched := lostHistoryMemory snapshot index s packet
  have patch := lost_history_memory base snapshot index s slot packet state slotAt live readFrame
  rw [patch] at retired cells
  have stable (address : Word) (safe : Separated address 8 s.sp 176 ∧ outsideWrites writes address) :
      t.mem.read64 address = s.mem.read64 address ∧ t.mem.canRead address 8 = s.mem.canRead address 8 := by
    obtain ⟨first, second⟩ := lostHistoryOutsideStack snapshot index s packet address safe.1
    obtain ⟨read, permission⟩ := addressedWordUnchanged patched t.mem address writes cells safe.2
    exact ⟨read.trans first, permission.trans second⟩
  have connWord (off : Nat) (valid : off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288]) :
      t.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) =
        s.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) :=
    (stable _ (lossFrame.connection off valid)).1
  have localWord (off : Nat) (valid : off ∈ [128, 136, 144, 152, 160]) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 off) = patched.read64 (s.sp + BitVec.ofNat 64 off) := by
    rw [stack]
    exact (addressedWordUnchanged patched t.mem _ writes cells (lossFrame.privateHistory off valid)).1
  have layout : HistoryWords t.mem (s.mem.read64 (s.sp + 128)) before.1 :=
    historyStable s.mem t.mem _ _ (fun off valid => stable _ (lossFrame.history off valid)) state.historyLayout
  obtain ⟨cursor, count, encoded⟩ := lost_prefix_history base snapshot index s slot packet state slotAt live lost readFrame
  have sameCursor : t.mem.read64 (t.sp + 128) = patched.read64 (s.sp + 128) := localWord 128 (by decide)
  have tLayout : HistoryWords t.mem (t.mem.read64 (t.sp + 128)) (prefixCursor snapshot.input (index + 1)).1 := by
    rw [sameCursor]
    have step := (prefix_lost snapshot.input index slot packet slotAt live lost).2.2.2
    rw [step]
    have expectedLayout := layout
    let used := fun row : HistoryEntry => decide (row.timeSent < packet.timeSent)
    by_cases qualifies : (packet.ackEliciting && snapshot.input.firstRTT.any (· < packet.timeSent)) = true
    · rw [if_pos qualifies]
      have suffix := historyWords_dropWhile t.mem (s.mem.read64 (s.sp + 128)) before.1 used expectedLayout
      change HistoryWords t.mem _ (before.1.dropWhile used)
      unfold patched lostHistoryMemory
      dsimp only
      rw [if_pos qualifies]
      obtain ⟨span, which⟩ := cursorStep_some before packet.timeSent
      rw [which]
      have reads := historyPatchWords (lookupScratch s) s.sp
        (s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 (24 * (before.1.takeWhile used).length))
        (BitVec.ofNat 64 (cursorStep before packet.timeSent).1.length) (BitVec.ofNat 64 span.earliest)
        (BitVec.ofNat 64 span.last) (BitVec.ofNat 64 span.best)
      rw [reads.1]
      exact suffix
    · rw [if_neg qualifies]
      unfold patched lostHistoryMemory
      dsimp only
      rw [if_neg qualifies]
      have keep := lookup_stable snapshot s (snapshot.stack + BitVec.ofNat 64 128)
        state.stack (readFrame.privateHistory 128 (by decide))
      have keepAtStack : (lookupScratch s).read64 (s.sp + 128) =
          s.mem.read64 (s.sp + 128) := by simpa only [state.stack] using keep
      rw [keepAtStack]
      exact expectedLayout
  have timer := (stable _ lossFrame.timer).1
  refine ⟨t, events, run, {
    pc := pc
    running := running
    image := image
    stack := stack.trans state.stack
    indexValue := next
    indexBound := Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp slotAt).choose
    connection := (regs 19#5 (by decide) (by decide) (by decide) (by decide)).trans state.connection
    stateBase := (regs 27#5 (by decide) (by decide) (by decide) (by decide)).trans state.stateBase
    space := congrArg BitVec.toNat (regs 20#5 (by decide) (by decide) (by decide) (by decide)) |>.trans state.space
    selectedSpace := (regs 21#5 (by decide) (by decide) (by decide) (by decide)).trans state.selectedSpace
    largest := by rw [regs 25#5 (by decide) (by decide) (by decide) (by decide)]; exact state.largest
    clock := (stable _ lossFrame.clock).1.trans state.clock
    nowValue := state.nowValue
    nowFinite := state.nowFinite
    latest := (connWord 2256 (by decide)).trans state.latest
    smooth := (connWord 2272 (by decide)).trans state.smooth
    latestValue := state.latestValue
    smoothValue := state.smoothValue
    first := (connWord 2288 (by decide)).trans state.first
    firstFinite := state.firstFinite
    delay := (regs 22#5 (by decide) (by decide) (by decide) (by decide)).trans state.delay
    cutoff := by
      rw [regs 23#5 (by decide) (by decide) (by decide) (by decide),
        regs 22#5 (by decide) (by decide) (by decide) (by decide)]
      exact state.cutoff
    sendBase := (connWord 2192 (by decide)).trans state.sendBase
    sendCapacity := (connWord 2200 (by decide)).trans state.sendCapacity
    sendHead := (connWord 2208 (by decide)).trans state.sendHead
    sendCount := congrArg BitVec.toNat (connWord 2216 (by decide)) |>.trans state.sendCount
    slots := ?_
    timer := by
      rw [(prefix_lost snapshot.input index slot packet slotAt live lost).2.1]
      exact (congrArg BitVec.toNat timer).trans state.timer
    maximum := maximum
    historyCursor := sameCursor.trans cursor
    historyCount := (congrArg BitVec.toNat (localWord 136 (by decide))).trans count
    historyLayout := tLayout
    historyState := ?_
  }⟩
  · intro j item atSlot
    have valid := (List.getElem?_eq_some_iff.mp atSlot).choose
    let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
      (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
    let address := snapshot.stateBase + offset
    have stableSlot (off : Nat) (legal : off ∈ [0, 8, 16]) (safe : j ≠ index ∨ off ≠ 16) :
        t.mem.read64 (address + BitVec.ofNat 64 off) = s.mem.read64 (address + BitVec.ofNat 64 off) := by
      obtain ⟨apart, preserved⟩ := lossFrame.slots j valid off legal
      exact (stable _ ⟨apart, preserved safe⟩).1
    have pn : t.mem.read64 address = s.mem.read64 address := by
      simpa only [BitVec.add_zero] using stableSlot 0 (by decide) (Or.inr (by decide))
    have sent : t.mem.read64 (address + 8) = s.mem.read64 (address + 8) :=
      stableSlot 8 (by decide) (Or.inr (by decide))
    by_cases same : j = index
    · subst j
      have equalSlot : slot = item := Option.some.inj (slotAt.symm.trans atSlot)
      subst item
      apply slot_prefix_succ_removed snapshot s.mem t.mem index slot packet live lost (state.slots index slot slotAt)
      refine ⟨pn, sent, ?_⟩
      have sameIndex : value s 24#5 = BitVec.ofNat 64 index := by
        apply BitVec.eq_of_toNat_eq
        rw [state.indexValue]
        simp [← state.indexValue]
      have record : value s 27#5 + recordOffset s = address := by
        rw [state.stateBase]
        unfold recordOffset
        rw [state.connection, state.sendBase, state.sendHead, state.sendCapacity, sameIndex]
        rfl
      rw [record] at retired
      have oldInfo := (lostHistoryOutsideStack snapshot index s packet (address + 16)
        (lossFrame.slots index valid 16 (by decide)).1).1
      rw [oldInfo] at retired
      exact retired
    · have info : t.mem.read64 (address + 16) = s.mem.read64 (address + 16) :=
        stableSlot 16 (by decide) (Or.inl same)
      have unchanged : SlotAtPrefix snapshot t.mem (index + 1) j item ↔
          SlotAtPrefix snapshot s.mem (index + 1) j item := by
        unfold SlotAtPrefix
        dsimp only
        simp only [address, offset] at pn sent info
        cases item.live <;> simp only [pn, sent, info] <;> exact Iff.rfl
      exact unchanged.mpr ((slot_prefix_succ_other snapshot s.mem index j item same).mpr (state.slots j item atSlot))
  · dsimp only
    rw [show t.mem.read64 (t.sp + 144) = _ from localWord 144 (by decide),
      show t.mem.read64 (t.sp + 152) = _ from localWord 152 (by decide),
      show t.mem.read64 (t.sp + 160) = _ from localWord 160 (by decide)]
    exact encoded

/-- Ownership supplied by the ring allocator and the separately verified
retirement routine, indexed by the current scanner state. -/
structure ScanStepReady (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot) : Prop where
  aligned : s.spAligned = true
  ring : RingSlotReady base s
  timerReadable : s.mem.canRead (snapshot.selectedSpace + 56) 8 = true
  timerWritable : s.mem.canWrite (snapshot.selectedSpace + 56) 8 = true
  timerCode : Separated base (4 * words.length) (snapshot.selectedSpace + 56) 8
  timerApart : Separated (snapshot.selectedSpace + 56) 8 s.sp 176
  readFrame : ScanReadFrame snapshot s (prefixCursor snapshot.input index).1
  loss : ∀ packet, slot.live = some packet → clearSlot snapshot.input packet = true →
    ∃ writes : Word → Prop,
      s.mem.canRead (snapshot.connection + 2288) 8 = true ∧
      Separated (s.mem.read64 (s.sp + 128)) (24 * (prefixCursor snapshot.input index).1.length) s.sp 176 ∧
      SweepOwned base s (prefixCursor snapshot.input index).1 (prefixCursor snapshot.input index).2
        (s.mem.read64 (value s 27#5 + recordOffset s + 8)) ∧
      LostScanReadFrame snapshot s (prefixCursor snapshot.input index).1 index writes ∧
      (∀ a : State, a.pc = addr base 127 → a.sp = s.sp →
        a.mem = lostScratch (slotScratchInput s) (prefixCursor snapshot.input index).1
          (prefixCursor snapshot.input index).2 → a.status = .Running →
        value a 0#5 = value s 27#5 + recordOffset s → value a 19#5 = snapshot.connection →
        value a 27#5 = snapshot.stateBase → LostRemovalPremise base writes a)

theorem scan_prefix_step (base : Word) (snapshot : ScanSnapshot) (index : Nat)
    (s : State) (slot : Expected.Slot)
    (state : ScanInvariant base snapshot index s)
    (slotAt : snapshot.input.occupied[index]? = some slot)
    (ready : ScanStepReady base snapshot index s slot) :
    ∃ t events, Fetched (program base) s events t ∧ ScanInvariant base snapshot (index + 1) t := by
  cases current : slot.live with
  | none =>
    apply scan_prefix_no_loss_preserved base snapshot index s slot state slotAt ready.aligned ready.ring
      ready.timerReadable ready.timerWritable ready.timerCode ready.timerApart ready.readFrame
    simp [current]
  | some packet =>
    cases lost : clearSlot snapshot.input packet with
    | false =>
      apply scan_prefix_no_loss_preserved base snapshot index s slot state slotAt ready.aligned ready.ring
        ready.timerReadable ready.timerWritable ready.timerCode ready.timerApart ready.readFrame
      intro p eq
      have same : packet = p := Option.some.inj (current.symm.trans eq)
      rwa [← same]
    | true =>
      obtain ⟨writes, first, apart, sweep, lossFrame, remove⟩ := ready.loss packet current lost
      exact scan_prefix_lost_preserved base snapshot index s slot packet writes state slotAt current lost
        ready.aligned ready.ring first apart sweep ready.readFrame lossFrame remove

/-- Fetched execution of the full scanner from any proven prefix to the
terminal count gate. The termination measure is the unscanned suffix length. -/
theorem scan_to_exhaustion (base : Word) (snapshot : ScanSnapshot) (index : Nat) (s : State)
    (state : ScanInvariant base snapshot index s)
    (owned : ∀ i t slot, ScanInvariant base snapshot i t → snapshot.input.occupied[i]? = some slot →
      ScanStepReady base snapshot i t slot) :
    ∃ t events, Fetched (program base) s events t ∧
      ScanInvariant base snapshot snapshot.input.occupied.length t := by
  have loop : ∀ left i a, snapshot.input.occupied.length = i + left →
      ScanInvariant base snapshot i a →
      ∃ t events, Fetched (program base) a events t ∧
        ScanInvariant base snapshot snapshot.input.occupied.length t := by
    intro left
    induction left with
    | zero =>
      intro i a total invariant
      have terminal : i = snapshot.input.occupied.length := by omega
      exact ⟨a, [], .done a, terminal ▸ invariant⟩
    | succ left ih =>
      intro i a total invariant
      have within : i < snapshot.input.occupied.length := by omega
      let slot := snapshot.input.occupied[i]
      have lookup : snapshot.input.occupied[i]? = some slot := List.getElem?_eq_getElem within
      obtain ⟨b, head, step, bInvariant⟩ :=
        scan_prefix_step base snapshot i a slot invariant lookup (owned i a slot invariant lookup)
      obtain ⟨t, tail, rest, final⟩ := ih (i + 1) b (by omega) bInvariant
      exact ⟨t, head ++ tail, fetchedAppend base a b t head tail step rest, final⟩
  exact loop (snapshot.input.occupied.length - index) index s (by have h := state.indexBound; omega) state

structure ScanEntryData (snapshot : ScanSnapshot) (s : State) : Prop where
  stack : s.sp = snapshot.stack
  connection : value s 19#5 = snapshot.connection
  stateBase : value s 27#5 = snapshot.stateBase
  space : (value s 20#5).toNat = snapshot.input.space
  selectedSpace : value s 21#5 = snapshot.selectedSpace
  largest : snapshot.input.largestAcked = some (value s 25#5).toNat
  clock : s.mem.read64 (snapshot.stateBase + 208) = snapshot.now
  nowValue : snapshot.now.toNat = snapshot.input.now
  nowFinite : snapshot.now.toNat < timerNone
  latest : s.mem.read64 (snapshot.connection + 2256) = snapshot.latestRTT
  smooth : s.mem.read64 (snapshot.connection + 2272) = snapshot.smoothRTT
  latestValue : snapshot.latestRTT.toNat = snapshot.input.latestRTT
  smoothValue : snapshot.smoothRTT.toNat = snapshot.input.smoothedRTT
  first : s.mem.read64 (snapshot.connection + 2288) = snapshot.input.firstRTT.elim unset (BitVec.ofNat 64)
  firstFinite : ∀ first ∈ snapshot.input.firstRTT, first < timerNone
  sendBase : s.mem.read64 (snapshot.connection + 2192) = snapshot.sendBase
  sendCapacity : s.mem.read64 (snapshot.connection + 2200) = snapshot.sendCapacity
  sendHead : s.mem.read64 (snapshot.connection + 2208) = snapshot.sendHead
  sendCount : (s.mem.read64 (snapshot.connection + 2216)).toNat = snapshot.input.occupied.length
  slots : ∀ j slot, snapshot.input.occupied[j]? = some slot → SlotAtPrefix snapshot s.mem 0 j slot
  historyLayout : HistoryWords s.mem snapshot.historyBase snapshot.input.history

structure ScanEntryOwned (base : Word) (snapshot : ScanSnapshot) (s : State) (trailer : Word) : Prop where
  aligned : s.spAligned = true
  frame : Separated base (4 * words.length) s.sp 176
  clock : Separated (snapshot.stateBase + 208) 8 s.sp 176
  connWords : ∀ off : Nat, off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288] →
    Separated (snapshot.connection + BitVec.ofNat 64 off) 8 s.sp 176
  slotWords : ∀ j : Nat, j < snapshot.input.occupied.length →
    ∀ off : Nat, off ∈ [0, 8, 16] →
      let offset := (Quic.RecordAt.offset (UInt64.ofBitVec snapshot.sendBase)
        (UInt64.ofBitVec snapshot.sendHead) (UInt64.ofBitVec snapshot.sendCapacity) (UInt64.ofNat j)).toBitVec
      Separated (snapshot.stateBase + offset + BitVec.ofNat 64 off) 8 s.sp 176
  historyWords : ∀ off : Nat, off + 8 ≤ 24 * snapshot.input.history.length →
    Separated (snapshot.historyBase + BitVec.ofNat 64 off) 8 s.sp 176
  timer : Separated (snapshot.selectedSpace + 56) 8 s.sp 176
  capRead : s.mem.canRead (snapshot.connection + 2200) 8 = true
  offsetRead : s.mem.canRead (snapshot.connection + 2192) 8 = true
  countReadable : s.mem.canRead (snapshot.connection + 2216) 8 = true
  historyWritable : ∀ off : Nat, off ∈ [128, 136, 144, 152, 160] →
    s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8 = true
  trailerAddr : trailer = snapshot.stateBase + (snapshot.sendBase + (snapshot.sendCapacity <<< (7 : Nat)))
  trailerWords : ∀ off : Nat, off ∈ [0, 16] → Separated (trailer + BitVec.ofNat 64 off) 8 s.sp 176
  historyReadable : s.mem.canRead trailer 8 = true
  historyCountReadable : s.mem.canRead (trailer + 16) 8 = true
  historyAddress : snapshot.stateBase + s.mem.read64 trailer = snapshot.historyBase
  historyCount : (s.mem.read64 (trailer + 16)).toNat = snapshot.input.history.length

private theorem stableStackPatches (original : Memory) (sp address : Word)
    (apart : Separated address 8 sp 176) :
    ∀ (changes : List (Nat × Word)), (∀ row ∈ changes, row.1 + 8 ≤ 176) →
      let patched := changes.foldl (fun mem row => mem.write64 (sp + BitVec.ofNat 64 row.1) row.2) original
      patched.read64 address = original.read64 address ∧ patched.canRead address 8 = original.canRead address 8 := by
  intro changes
  induction changes generalizing original with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons row rest ih =>
    intro fit
    have tail := ih (original.write64 (sp + BitVec.ofNat 64 row.1) row.2)
      (fun item inRest => fit item (List.mem_cons_of_mem _ inRest))
    obtain ⟨read, _, value⟩ := wordStable original _ address row.2
      (outsideStackWord sp address row.1 apart (fit row (by simp)))
    exact ⟨tail.1.trans value, tail.2.trans read⟩

set_option maxHeartbeats 2000000 in
theorem initialize_nonempty_scan (base : Word) (snapshot : ScanSnapshot) (s : State) (trailer : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 41)
    (data : ScanEntryData snapshot s) (owned : ScanEntryOwned base snapshot s trailer)
    (nonempty : snapshot.input.occupied ≠ [])
    (timerReset : s.mem.read64 (snapshot.selectedSpace + 56) = unset)
    (delay : value s 22#5 = wordDelay snapshot.latestRTT snapshot.smoothRTT)
    (cutoff : value s 23#5 = wordCutoff snapshot.now (value s 22#5)) :
    ∃ t events, Fetched (program base) s events t ∧ ScanInvariant base snapshot 0 t := by
  let changes : List (Nat × Word) := [(144, 0), (152, 0), (160, 0)]
  obtain ⟨a, runA, pcA, spA, memA, imageA, liveA, _, indexA, maxA, regsA⟩ :=
    start_ring_scan base s image running pc owned.aligned owned.frame
      (owned.historyWritable 144 (by decide)) (owned.historyWritable 152 (by decide)) (owned.historyWritable 160 (by decide))
      (by rw [data.connection]; exact owned.countReadable) (by rw [data.connection]; exact owned.connWords 2216 (by decide))
  have countPresent : s.mem.read64 (value s 19#5 + 2216) ≠ 0#64 := by
    rw [data.connection]
    intro zero
    have count := data.sendCount
    rw [zero] at count
    exact nonempty (List.length_eq_zero_iff.mp count.symm)
  rw [if_neg countPresent] at pcA
  have stableA (address : Word) (apart : Separated address 8 s.sp 176) :
      a.mem.read64 address = s.mem.read64 address ∧ a.mem.canRead address 8 = s.mem.canRead address 8 := by
    rw [memA]
    exact stableStackPatches s.mem s.sp address apart changes (by
      intro row h
      simp [changes] at h
      rcases h with eq | eq | eq <;> rw [eq] <;> decide)
  have capacityA : a.mem.read64 (value a 19#5 + 2200) = snapshot.sendCapacity := by
    rw [regsA 19#5 (by decide) (by decide) (by decide), data.connection]
    exact (stableA _ (owned.connWords 2200 (by decide))).1.trans data.sendCapacity
  have baseA : a.mem.read64 (value a 19#5 + 2192) = snapshot.sendBase := by
    rw [regsA 19#5 (by decide) (by decide) (by decide), data.connection]
    exact (stableA _ (owned.connWords 2192 (by decide))).1.trans data.sendBase
  have nodeA := (regsA 27#5 (by decide) (by decide) (by decide)).trans data.stateBase
  have connA := (regsA 19#5 (by decide) (by decide) (by decide)).trans data.connection
  have addressA := (stableA trailer (by simpa only [BitVec.add_zero] using owned.trailerWords 0 (by decide))).1
  have countA : a.mem.read64 (trailer + 16) = s.mem.read64 (trailer + 16) :=
    (stableA _ (owned.trailerWords 16 (by decide))).1
  obtain ⟨t, runB, pcT, spT, memT, imageT, liveT, regsT⟩ :=
    load_history_trailer base a imageA liveA pcA (by simpa only [State.spAligned, spA] using owned.aligned)
      (by rw [spA]; exact owned.frame) (by rw [connA]; exact ((stableA (snapshot.connection + 2200) (owned.connWords 2200 (by decide))).2).trans owned.capRead)
      (by rw [connA]; exact ((stableA (snapshot.connection + 2192) (owned.connWords 2192 (by decide))).2).trans owned.offsetRead) trailer
      (by rw [nodeA, baseA, capacityA]; exact owned.trailerAddr)
      (by exact ((stableA (trailer + 16) (owned.trailerWords 16 (by decide))).2).trans owned.historyCountReadable)
      (by rw [(stableA trailer (by simpa only [BitVec.add_zero] using owned.trailerWords 0 (by decide))).2]
          exact owned.historyReadable)
      (by rw [spA, memA, write64_canWrite, write64_canWrite, write64_canWrite]; exact owned.historyWritable 128 (by decide))
      (by rw [spA, memA, write64_canWrite, write64_canWrite, write64_canWrite]; exact owned.historyWritable 136 (by decide))
  rw [nodeA, addressA, countA, owned.historyAddress, spA, memA] at memT
  let changesT := changes ++ [(128, snapshot.historyBase), (136, s.mem.read64 (trailer + 16))]
  have stableT (address : Word) (apart : Separated address 8 s.sp 176) :
      t.mem.read64 address = s.mem.read64 address ∧ t.mem.canRead address 8 = s.mem.canRead address 8 := by
    rw [memT]
    exact stableStackPatches s.mem s.sp address apart changesT (by
      intro row h
      simp [changesT, changes] at h
      rcases h with eq | eq | eq | eq | eq <;> rw [eq] <;> simp)
  have connWord (off : Nat) (valid : off ∈ [2192, 2200, 2208, 2216, 2256, 2272, 2288]) :
      t.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) =
        s.mem.read64 (snapshot.connection + BitVec.ofNat 64 off) :=
    (stableT _ (owned.connWords off valid)).1
  have register (r : BitVec 5) (lo : 19 ≤ r.toNat) (notIndex : r ≠ 24#5) (notMax : r ≠ 26#5) :
      value t r = value s r := by
    have r9 : r ≠ 9#5 := by intro eq; subst r; revert lo; decide
    have r10 : r ≠ 10#5 := by intro eq; subst r; revert lo; decide
    exact (regsT r r9 r10).trans (regsA r r9 notIndex notMax)
  have stackT := spT.trans spA
  have privateWord (address : Nat) (word : Word)
      (contents : (address = 128 ∧ word = snapshot.historyBase) ∨
        (address = 136 ∧ word = s.mem.read64 (trailer + 16)) ∨
        (address = 144 ∧ word = 0) ∨ (address = 152 ∧ word = 0) ∨ (address = 160 ∧ word = 0)) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 address) = word := by
    rw [stackT, memT]
    change (((((s.mem.write64 (s.sp + BitVec.ofNat 64 144) 0).write64
      (s.sp + BitVec.ofNat 64 152) 0).write64 (s.sp + BitVec.ofNat 64 160) 0).write64
      (s.sp + BitVec.ofNat 64 128) snapshot.historyBase).write64 (s.sp + BitVec.ofNat 64 136)
      (s.mem.read64 (trailer + 16))).read64 (s.sp + BitVec.ofNat 64 address) = word
    rcases contents with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp (disch := decide) only [word_roundtrip, localFramePatchRead]
  have noneValue := (prefix_zero snapshot.input).1
  have historyValue := (prefix_zero snapshot.input).2
  have actualCursor : t.mem.read64 (t.sp + 128) = snapshot.historyBase :=
    privateWord 128 snapshot.historyBase (Or.inl ⟨rfl, rfl⟩)
  have actualCount : t.mem.read64 (t.sp + 136) = s.mem.read64 (trailer + 16) :=
    privateWord 136 (s.mem.read64 (trailer + 16)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨t, _, fetchedAppend base s a t _ _ runA runB, {
    pc := pcT
    running := liveT
    image := imageT
    stack := stackT.trans data.stack
    indexValue := by rw [regsT 24#5 (by decide) (by decide), indexA]; rfl
    indexBound := Nat.zero_le _
    connection := (register 19#5 (by decide) (by decide) (by decide)).trans data.connection
    stateBase := (register 27#5 (by decide) (by decide) (by decide)).trans data.stateBase
    space := congrArg BitVec.toNat (register 20#5 (by decide) (by decide) (by decide)) |>.trans data.space
    selectedSpace := (register 21#5 (by decide) (by decide) (by decide)).trans data.selectedSpace
    largest := by rw [register 25#5 (by decide) (by decide) (by decide)]; exact data.largest
    clock := (stableT _ owned.clock).1.trans data.clock
    nowValue := data.nowValue
    nowFinite := data.nowFinite
    latest := (connWord 2256 (by decide)).trans data.latest
    smooth := (connWord 2272 (by decide)).trans data.smooth
    latestValue := data.latestValue
    smoothValue := data.smoothValue
    first := (connWord 2288 (by decide)).trans data.first
    firstFinite := data.firstFinite
    delay := (register 22#5 (by decide) (by decide) (by decide)).trans delay
    cutoff := by rw [register 23#5 (by decide) (by decide) (by decide), register 22#5 (by decide) (by decide) (by decide)]; exact cutoff
    sendBase := (connWord 2192 (by decide)).trans data.sendBase
    sendCapacity := (connWord 2200 (by decide)).trans data.sendCapacity
    sendHead := (connWord 2208 (by decide)).trans data.sendHead
    sendCount := congrArg BitVec.toNat (connWord 2216 (by decide)) |>.trans data.sendCount
    slots := ?_
    timer := by rw [noneValue, (stableT _ owned.timer).1, timerReset]; rfl
    maximum := by rw [noneValue, regsT 26#5 (by decide) (by decide), maxA]; rfl
    historyCursor := by rw [historyValue, actualCursor]; simp
    historyCount := by rw [historyValue, actualCount]; exact owned.historyCount
    historyLayout := by
      rw [historyValue, actualCursor]; dsimp only
      exact historyStable s.mem t.mem snapshot.historyBase _ (fun off valid => stableT _ (owned.historyWords off valid)) data.historyLayout
    historyState := ?_
  }⟩
  · intro j slot h
    have valid := (List.getElem?_eq_some_iff.mp h).choose
    have pn := (stableT _ (owned.slotWords j valid 0 (by decide))).1
    have sent := (stableT _ (owned.slotWords j valid 8 (by decide))).1
    have info := (stableT _ (owned.slotWords j valid 16 (by decide))).1
    have fields := data.slots j slot h
    unfold SlotAtPrefix at fields ⊢
    dsimp only at fields ⊢
    simp only [BitVec.add_zero] at pn
    rw [pn, show t.mem.read64 (_ + 8) = _ from sent, show t.mem.read64 (_ + 16) = _ from info]
    exact fields
  · rw [historyValue]
    dsimp only
    rw [show t.mem.read64 (t.sp + 144) = 0 from privateWord 144 0 (by simp),
      show t.mem.read64 (t.sp + 152) = 0 from privateWord 152 0 (by simp),
      show t.mem.read64 (t.sp + 160) = 0 from privateWord 160 0 (by simp)]
    decide

/-- At exhausted count, the machine's dispatch summary is the A.10/B.8
summary and the RFC pairwise persistent-congestion calculation. -/
theorem exhausted_scan_summary (base : Word) (snapshot : ScanSnapshot) (s : State)
    (state : ScanInvariant base snapshot snapshot.input.occupied.length s)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    let input := snapshot.input
    let expected := detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
      input.largestAcked (input.occupied.filterMap Expected.Slot.live)
    (s.mem.read64 (snapshot.selectedSpace + 56)).toNat = encodeLossTime expected.lossTime ∧
      (value s 26#5).toNat = latestInFlightLoss expected.lost ∧
      (s.mem.read64 (s.sp + 160)).toNat =
        persistentCongestionSpan input.firstRTT input.history expected.lost := by
  have full : prefixPackets snapshot.input snapshot.input.occupied.length =
      snapshot.input.occupied.filterMap Expected.Slot.live := by
    unfold prefixPackets
    rw [List.take_length]
  let result := prefixResult snapshot.input snapshot.input.occupied.length
  have referenceSpan := cursorSpan_correct snapshot.input.firstRTT snapshot.input.history result.lost
    historyOrdered lostOrdered
  have stored : (s.mem.read64 (s.sp + 160)).toNat =
      cursorSpan snapshot.input.firstRTT snapshot.input.history result.lost := by
    have history := state.historyState
    cases h : snapshot.input.firstRTT with
    | none =>
      simp only [prefixCursor, h] at history
      simp only [cursorSpan]
      exact history.2.2
    | some first =>
      unfold cursorSpan
      simp only [prefixCursor, h] at history
      let endpoints := (result.lost.filter
        (fun p => p.ackEliciting && decide (first < p.timeSent))).map Packet.timeSent
      change (match (endpoints.foldl cursorStep (snapshot.input.history, none)).snd with
        | none => _ | some sweep => _) at history
      change _ = (match (endpoints.foldl cursorStep (snapshot.input.history, none)).snd with
        | none => 0 | some sweep => sweep.best)
      cases stateEq : (endpoints.foldl cursorStep (snapshot.input.history, none)).snd with
      | none =>
        rw [stateEq] at history
        exact history.2.2
      | some current =>
        rw [stateEq] at history
        exact history.2.2.1
  have timer := state.timer
  have maximum := state.maximum
  change (s.mem.read64 (s.sp + 160)).toNat = _ at stored
  have span := stored.trans referenceSpan
  simp only [prefixResult, full, result] at timer maximum span
  exact ⟨timer, maximum, span⟩

/-- The count gate fetches the exit path with the final RFC summary intact. -/
theorem exhausted_scan_gate (base : Word) (snapshot : ScanSnapshot) (s : State)
    (state : ScanInvariant base snapshot snapshot.input.occupied.length s)
    (readable : s.mem.canRead (snapshot.connection + 2216) 8 = true)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    let input := snapshot.input
    let result := detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
      input.largestAcked (input.occupied.filterMap Expected.Slot.live)
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 130 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → value t r = value s r) ∧
      (t.mem.read64 (snapshot.selectedSpace + 56)).toNat = encodeLossTime result.lossTime ∧
      (value t 26#5).toNat = latestInFlightLoss result.lost ∧
      (t.mem.read64 (t.sp + 160)).toNat = persistentCongestionSpan input.firstRTT input.history result.lost := by
  obtain ⟨t, run, pc, memory, stack, running, registers⟩ := ring_count_guard base s
    state.image state.running state.pc (state.connection.symm ▸ readable)
  rw [state.connection, state.sendCount, state.indexValue, if_pos (Nat.le_refl _)] at pc
  obtain ⟨timer, maximum, span⟩ := exhausted_scan_summary base snapshot s state historyOrdered lostOrdered
  exact ⟨t, _, run, pc, stack, memory, running, registers, by rwa [memory],
    by rwa [registers 26#5 (by decide)], by rwa [memory, stack]⟩


/-- All fetched nonempty-ring instructions from the initialized recovery values
to the congestion-dispatch entry, with the full RFC scan observations. -/
theorem nonempty_scan_to_dispatch (base : Word) (snapshot : ScanSnapshot) (s : State) (trailer : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 41)
    (data : ScanEntryData snapshot s) (owned : ScanEntryOwned base snapshot s trailer)
    (nonempty : snapshot.input.occupied ≠ [])
    (timerReset : s.mem.read64 (snapshot.selectedSpace + 56) = unset)
    (delay : value s 22#5 = wordDelay snapshot.latestRTT snapshot.smoothRTT)
    (cutoff : value s 23#5 = wordCutoff snapshot.now (value s 22#5))
    (stepOwned : ∀ i t slot, ScanInvariant base snapshot i t → snapshot.input.occupied[i]? = some slot →
      ScanStepReady base snapshot i t slot)
    (finalCount : ∀ t, ScanInvariant base snapshot snapshot.input.occupied.length t →
      t.mem.canRead (snapshot.connection + 2216) 8 = true)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    let input := snapshot.input
    let result := detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
      input.largestAcked (input.occupied.filterMap Expected.Slot.live)
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 130 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 19#5 = snapshot.connection ∧ value t 27#5 = snapshot.stateBase ∧
      (t.mem.read64 (snapshot.selectedSpace + 56)).toNat = encodeLossTime result.lossTime ∧
      (value t 26#5).toNat = latestInFlightLoss result.lost ∧
      (t.mem.read64 (t.sp + 160)).toNat = persistentCongestionSpan input.firstRTT input.history result.lost ∧
      ∀ j slot, input.occupied[j]? = some slot → SlotAtPrefix snapshot t.mem input.occupied.length j slot := by
  obtain ⟨a, eA, runA, invariant⟩ := initialize_nonempty_scan base snapshot s trailer image running pc
    data owned nonempty timerReset delay cutoff
  obtain ⟨b, _, runB, final⟩ := scan_to_exhaustion base snapshot 0 a invariant stepOwned
  obtain ⟨t, _, runT, exit, stack, mem, live, regs, timer, maximum, span⟩ := exhausted_scan_gate base snapshot b
    final (finalCount b final) historyOrdered lostOrdered
  exact ⟨t, _, fetchedAppend base s b t _ _ (fetchedAppend base s a b eA _ runA runB) runT,
    exit, stack.trans (final.stack.trans data.stack.symm), live, mem.symm ▸ final.image,
    (regs 19#5 (by decide)).trans final.connection, (regs 27#5 (by decide)).trans final.stateBase,
    timer, maximum, span, fun j slot atSlot => mem.symm ▸ final.slots j slot atSlot⟩


structure AcknowledgedSpaceReady (base : Word) (s : State) : Prop where
  writable : s.mem.canWrite (value s 0#5 + 56) 8 = true
  largestReadable : s.mem.canRead (value s 0#5 + 16) 8 = true
  timerCode : Separated base (4 * words.length) (value s 0#5 + 56) 8
  present : s.mem.read64 (value s 0#5 + 16) ≠ unset
  latestRead : s.mem.canRead (value s 19#5 + 2256) 8 = true
  smoothRead : s.mem.canRead (value s 19#5 + 2272) 8 = true
  clockRead : s.mem.canRead (value s 27#5 + 208) 8 = true
  clockApart : Separated (value s 27#5 + 208) 8 (value s 0#5 + 56) 8
  latestApart : Separated (value s 19#5 + 2256) 8 (value s 0#5 + 56) 8
  smoothApart : Separated (value s 19#5 + 2272) 8 (value s 0#5 + 56) 8
  finiteNow : (s.mem.read64 (value s 27#5 + 208)).toNat < timerNone

/-- Clear the selected timer and compute the exact cutoff before scanning. -/
theorem acknowledged_space_initialization (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 20)
    (owned : AcknowledgedSpaceReady base s) :
    let timer := value s 0#5 + 56
    let largest := s.mem.read64 (value s 0#5 + 16)
    let latest := s.mem.read64 (value s 19#5 + 2256)
    let smooth := s.mem.read64 (value s 19#5 + 2272)
    let now := s.mem.read64 (value s 27#5 + 208)
    ∃ a events, Fetched (program base) s events a ∧
      a.pc = addr base 41 ∧ a.sp = s.sp ∧ a.status = .Running ∧ HasImage base a.mem ∧
      a.mem = s.mem.write64 timer unset ∧ a.mem.read64 timer = unset ∧
      value a 21#5 = value s 0#5 ∧ value a 25#5 = largest ∧
      value a 22#5 = wordDelay latest smooth ∧ value a 23#5 = wordCutoff now (wordDelay latest smooth) ∧
      ∀ r : BitVec 5, r ∈ [19#5, 20#5, 27#5] → value a r = value s r := by
  let timer := value s 0#5 + 56
  obtain ⟨a, eA, pcA, memA, imageA, spA, liveA, spaceA, largestA, regsA⟩ :=
    reset_selected_timer base s image running pc owned.writable owned.largestReadable owned.timerCode
  rw [if_neg owned.present] at pcA
  have connA := regsA 19#5 (by decide) (by decide) (by decide)
  have nodeA := regsA 27#5 (by decide) (by decide) (by decide)
  have aStable (address : Word) (apart : Separated address 8 timer 8) :
      a.mem.read64 address = s.mem.read64 address ∧ a.mem.canRead address 8 = s.mem.canRead address 8 := by
    rw [memA]
    have ⟨permission, _, word⟩ := wordStable s.mem timer address unset apart
    exact ⟨word, permission⟩
  have latestA : a.mem.read64 (value a 19#5 + 2256) = s.mem.read64 (value s 19#5 + 2256) := by
    rw [connA]; exact (aStable _ owned.latestApart).1
  have smoothA : a.mem.read64 (value a 19#5 + 2272) = s.mem.read64 (value s 19#5 + 2272) := by
    rw [connA]; exact (aStable _ owned.smoothApart).1
  have nowA : a.mem.read64 (value a 27#5 + 208) = s.mem.read64 (value s 27#5 + 208) := by
    rw [nodeA]; exact (aStable _ owned.clockApart).1
  obtain ⟨t, eT, pcT, memT, spT, liveT, delay, cutoff, regsT⟩ := delay_and_cutoff base a imageA liveA pcA
    (by rw [connA]; exact (aStable _ owned.latestApart).2.trans owned.latestRead)
    (by rw [connA]; exact (aStable _ owned.smoothApart).2.trans owned.smoothRead)
    (by rw [nodeA]; exact (aStable _ owned.clockApart).2.trans owned.clockRead)
    (by rw [nowA]; exact owned.finiteNow)
  rw [latestA, smoothA] at delay cutoff
  rw [nowA] at cutoff
  have memory := memT.trans memA
  refine ⟨t, _, fetchedAppend base s a t _ _ eA eT, pcT, spT.trans spA, liveT, memT.symm ▸ imageA, memory,
    ?_, (regsT 21#5 (by decide) (by decide) (by decide) (by decide)).trans spaceA,
    (regsT 25#5 (by decide) (by decide) (by decide) (by decide)).trans largestA, delay, cutoff, ?_⟩
  · rw [memory]
    exact word_roundtrip _ _ _
  · intro r listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact (regsT 19#5 (by decide) (by decide) (by decide) (by decide)).trans
        (regsA 19#5 (by decide) (by decide) (by decide))
    · exact (regsT 20#5 (by decide) (by decide) (by decide) (by decide)).trans
        (regsA 20#5 (by decide) (by decide) (by decide))
    · exact (regsT 27#5 (by decide) (by decide) (by decide) (by decide)).trans
        (regsA 27#5 (by decide) (by decide) (by decide))

def afterNewReno (s : State) : Memory :=
  let conn := value s 19#5
  let sent := value s 26#5
  let now := s.mem.read64 (value s 27#5 + 208)
  let old := Quic.CCLost.snapshot s.mem.read64 conn
  let memory := if sent = 0#64 then s.mem else s.mem.write64 (s.sp + 96) sent
  let result := Quic.CCLost.transition old sent now
  if Quic.CCLost.newEpoch old sent then
    ((memory.write64 (conn + 0x8c8) result.recovery).write64 (conn + 0x8c0) result.threshold).write64
      (conn + 0x8b8) result.window
  else memory

def afterPersistent (mem : Memory) (conn stack : Word) : Memory :=
  let span := (mem.read64 (stack + 160)).toNat
  let duration := 3 * ((mem.read64 (conn + 0x8e0)).toNat +
    max (4 * (mem.read64 (conn + 0x8e8)).toNat) 1000 + (mem.read64 (conn + 0x830)).toNat)
  if duration < span then ((mem.write64 (conn + 0x8b8) 2400).write64
    (conn + 0x8c8) 0).write64 (conn + 0x8d8) (mem.read64 (conn + 0x8d0)) else mem

/-- The ARM64 postscan path executes both linked congestion transitions and
the caller's ABI return. Ownership for each leaf is stated at its actual entry. -/
theorem finish_congestion_tail (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (aligned : s.spAligned = true)
    (writeTime : s.mem.canWrite (s.sp + 96) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (newRenoOwned : value s 26#5 ≠ 0#64 → NewRenoOwned base s)
    (clockStack : Separated (value s 27#5 + 208) 8 s.sp 176)
    (newImage : HasImage base (afterNewReno s))
    (readSpan : (afterNewReno s).canRead (s.sp + 160) 8 = true)
    (persistentOwned : ∀ a : State, a.pc = addr base 136 → a.sp = s.sp →
      a.status = .Running → a.mem = afterNewReno s → value a 19#5 = value s 19#5 →
      a.mem.read64 (a.sp + 160) ≠ 0#64 → PersistentOwned base a)
    (finalImage : HasImage base (afterPersistent (afterNewReno s) (value s 19#5) s.sp))
    (savedReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      (afterPersistent (afterNewReno s) (value s 19#5) s.sp).canRead
        (s.sp + BitVec.ofNat 64 offset) 8 = true) :
    let mem := afterPersistent (afterNewReno s) (value s 19#5) s.sp
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧ t.mem = mem ∧
      t.status = .Running ∧ value t 0#5 = 0 ∧
      value t 29#5 = mem.read64 s.sp ∧ value t 30#5 = mem.read64 (s.sp + 8) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
        value t r = mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (r.toNat - 19))) := by
  obtain ⟨a, eventsA, runA, pcA, spA, liveA, memA, regsA⟩ :=
    newreno_stage base s image running pc aligned writeTime frame newRenoOwned clockStack
  change a.mem = afterNewReno s at memA
  have connA := regsA 19#5 (by decide) (by decide)
  obtain ⟨b, eventsB, runB, pcB, spB, liveB, memB, _⟩ :=
    persistent_congestion_stage base a (memA.symm ▸ newImage) liveA pcA
      (by simpa only [State.spAligned, spA] using aligned)
      (by rwa [memA, spA]) (persistentOwned a pcA spA liveA memA connA)
  change b.mem = afterPersistent a.mem (value a 19#5) a.sp at memB
  rw [memA, spA, connA] at memB
  have stackB := spB.trans spA
  obtain ⟨t, _, returnRun, ret, stack, memory, live, status, fp, lr, saved⟩ :=
    finish_success_return base b (memB.symm ▸ finalImage) liveB pcB
      (by simpa only [State.spAligned, stackB] using aligned)
      (fun offset multiple fit => by rw [memB, stackB]; exact savedReadable offset multiple fit)
  rw [memB, stackB] at ret fp lr saved
  rw [stackB] at stack
  exact ⟨t, _, fetchedAppend base s b t _ _ (fetchedAppend base s a b eventsA eventsB runA runB) returnRun,
    ret, stack, memory.trans memB, live, status, fp, lr, saved⟩

/-- Fetched composition for the valid, largest-ACK-present, nonempty-ring partition. -/
theorem nonempty_loss_detection_from_selected_space (base : Word) (snapshot : ScanSnapshot)
    (s : State) (trailer : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 20)
    (initial : AcknowledgedSpaceReady base s)
    (selected : value s 0#5 = snapshot.selectedSpace)
    (latest : s.mem.read64 (value s 19#5 + 2256) = snapshot.latestRTT)
    (smooth : s.mem.read64 (value s 19#5 + 2272) = snapshot.smoothRTT)
    (clock : s.mem.read64 (value s 27#5 + 208) = snapshot.now)
    (prepared : ∀ a, a.sp = s.sp →
      a.mem = s.mem.write64 (snapshot.selectedSpace + 56) unset →
      value a 21#5 = snapshot.selectedSpace → value a 25#5 = s.mem.read64 (snapshot.selectedSpace + 16) →
      (∀ r : BitVec 5, r ∈ [19#5, 20#5, 27#5] → value a r = value s r) →
      ScanEntryData snapshot a ∧ ScanEntryOwned base snapshot a trailer)
    (nonempty : snapshot.input.occupied ≠ [])
    (stepOwned : ∀ i t slot, ScanInvariant base snapshot i t → snapshot.input.occupied[i]? = some slot →
      ScanStepReady base snapshot i t slot)
    (finalCount : ∀ t, ScanInvariant base snapshot snapshot.input.occupied.length t →
      t.mem.canRead (snapshot.connection + 2216) 8 = true)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    let input := snapshot.input
    let result := detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
      input.largestAcked (input.occupied.filterMap Expected.Slot.live)
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 130 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 19#5 = snapshot.connection ∧ value t 27#5 = snapshot.stateBase ∧
      (t.mem.read64 (snapshot.selectedSpace + 56)).toNat = encodeLossTime result.lossTime ∧
      (value t 26#5).toNat = latestInFlightLoss result.lost ∧
      (t.mem.read64 (t.sp + 160)).toNat = persistentCongestionSpan input.firstRTT input.history result.lost ∧
      ∀ j slot, input.occupied[j]? = some slot → SlotAtPrefix snapshot t.mem input.occupied.length j slot := by
  obtain ⟨a, eA, runA, pcA, spA, liveA, imageA, memA, resetA, spaceA, largestA, delayA, cutoffA, preservedA⟩ :=
    acknowledged_space_initialization base s image running pc initial
  rw [selected] at memA resetA spaceA largestA
  rw [latest, smooth] at delayA cutoffA
  rw [clock, ← delayA] at cutoffA
  obtain ⟨dataA, ownedA⟩ := prepared a spA memA spaceA largestA preservedA
  obtain ⟨t, eT, runT, exit, stack, live, code, conn, node, timer, maxSent, span, slots⟩ :=
    nonempty_scan_to_dispatch base snapshot a trailer imageA liveA pcA dataA ownedA
      nonempty resetA delayA cutoffA stepOwned finalCount historyOrdered lostOrdered
  exact ⟨t, _, fetchedAppend base s a t eA eT runA runT, exit, stack.trans spA,
    live, code, conn, node, timer, maxSent, span, slots⟩


structure CongestionTailOwned (base : Word) (s : State) : Prop where
  aligned : s.spAligned = true
  writeTime : s.mem.canWrite (s.sp + 96) 8 = true
  frame : Separated base (4 * words.length) s.sp 176
  newRenoOwned : value s 26#5 ≠ 0#64 → NewRenoOwned base s
  clockStack : Separated (value s 27#5 + 208) 8 s.sp 176
  newImage : HasImage base (afterNewReno s)
  readSpan : (afterNewReno s).canRead (s.sp + 160) 8 = true
  persistentOwned : ∀ a : State, a.pc = addr base 136 → a.sp = s.sp →
    a.status = .Running → a.mem = afterNewReno s → value a 19#5 = value s 19#5 →
    a.mem.read64 (a.sp + 160) ≠ 0#64 → PersistentOwned base a
  finalImage : HasImage base (afterPersistent (afterNewReno s) (value s 19#5) s.sp)
  savedReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
    (afterPersistent (afterNewReno s) (value s 19#5) s.sp).canRead
      (s.sp + BitVec.ofNat 64 offset) 8 = true

def scanDispatchResult (snapshot : ScanSnapshot) : Result :=
  let input := snapshot.input
  detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
    input.largestAcked (input.occupied.filterMap Expected.Slot.live)

/-- Machine observations at the linked detector's congestion-call boundary. -/
structure ScanDispatch (base : Word) (snapshot : ScanSnapshot) (s t : State) : Prop where
  pc : t.pc = addr base 130
  stack : t.sp = s.sp
  running : t.status = .Running
  image : HasImage base t.mem
  connection : value t 19#5 = snapshot.connection
  stateBase : value t 27#5 = snapshot.stateBase
  timer : (t.mem.read64 (snapshot.selectedSpace + 56)).toNat = encodeLossTime (scanDispatchResult snapshot).lossTime
  maximum : (value t 26#5).toNat = latestInFlightLoss (scanDispatchResult snapshot).lost
  span : (t.mem.read64 (t.sp + 160)).toNat = persistentCongestionSpan snapshot.input.firstRTT
    snapshot.input.history (scanDispatchResult snapshot).lost
  slots : ∀ j slot, snapshot.input.occupied[j]? = some slot →
    SlotAtPrefix snapshot t.mem snapshot.input.occupied.length j slot

/-- All execution after the selected-space lookup, including the exact
nonempty scan and both congestion transitions with their checked leaves. -/
theorem nonempty_loss_detection_return (base : Word) (snapshot : ScanSnapshot)
    (s : State) (trailer : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 20)
    (initial : AcknowledgedSpaceReady base s)
    (selected : value s 0#5 = snapshot.selectedSpace)
    (latest : s.mem.read64 (value s 19#5 + 2256) = snapshot.latestRTT)
    (smooth : s.mem.read64 (value s 19#5 + 2272) = snapshot.smoothRTT)
    (clock : s.mem.read64 (value s 27#5 + 208) = snapshot.now)
    (prepared : ∀ a, a.sp = s.sp →
      a.mem = s.mem.write64 (snapshot.selectedSpace + 56) unset →
      value a 21#5 = snapshot.selectedSpace → value a 25#5 = s.mem.read64 (snapshot.selectedSpace + 16) →
      (∀ r : BitVec 5, r ∈ [19#5, 20#5, 27#5] → value a r = value s r) →
      ScanEntryData snapshot a ∧ ScanEntryOwned base snapshot a trailer)
    (nonempty : snapshot.input.occupied ≠ [])
    (stepOwned : ∀ i t slot, ScanInvariant base snapshot i t → snapshot.input.occupied[i]? = some slot →
      ScanStepReady base snapshot i t slot)
    (finalCount : ∀ t, ScanInvariant base snapshot snapshot.input.occupied.length t →
      t.mem.canRead (snapshot.connection + 2216) 8 = true)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent))
    (tail : ∀ t, ScanDispatch base snapshot s t → CongestionTailOwned base t) :
    ∃ (a t : State) (eA eT : List MachineEvent),
      Fetched (program base) s eA a ∧ ScanDispatch base snapshot s a ∧ Fetched (program base) a eT t ∧
      t.mem = afterPersistent (afterNewReno a) snapshot.connection s.sp ∧
      t.pc = t.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      value t 29#5 = t.mem.read64 s.sp ∧ value t 30#5 = t.mem.read64 (s.sp + 8) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
        value t r = t.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (r.toNat - 19))) := by
  obtain ⟨a, events, runA, aPC, stack, aLive, aImage, conn, node, timer, maximum, span, slots⟩ :=
    nonempty_loss_detection_from_selected_space base snapshot s trailer image running pc initial
      selected latest smooth clock prepared nonempty stepOwned finalCount historyOrdered lostOrdered
  have dispatch : ScanDispatch base snapshot s a := ⟨aPC, stack, aLive, aImage, conn, node, timer, maximum, span, slots⟩
  have owned := tail a dispatch
  obtain ⟨t, eT, runT, ret, spT, memT, live, status, fp, lr, saved⟩ :=
    finish_congestion_tail base a aImage aLive aPC owned.aligned owned.writeTime owned.frame
      owned.newRenoOwned owned.clockStack owned.newImage owned.readSpan owned.persistentOwned
      owned.finalImage owned.savedReadable
  rw [← memT, stack] at ret fp lr saved
  rw [stack] at spT
  rw [stack, conn] at memT
  exact ⟨a, t, events, eT, runA, dispatch, runT, memT, ret, spT, live, status, fp, lr, saved⟩


structure DetectorEntryOwned (base : Word) (s : State) : Prop where
  aligned : s.spAligned = true
  frame : Separated base (4 * words.length) (stackBase s) 176
  leafImage : Quic.Space.ARM64.HasImage (addr base 17 - 4308) s.mem
  leafFrame : Separated (addr base 17 - 4308) 28 (stackBase s) 176
  savedWritable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
    s.mem.canWrite (stackBase s + BitVec.ofNat 64 offset) 8 = true
  writeIndex : s.mem.canWrite (stackBase s + 112) 8 = true
  readIndex : s.mem.canRead (stackBase s + 112) 8 = true
  writeResult : s.mem.canWrite (stackBase s + 120) 8 = true
  readResult : s.mem.canRead (stackBase s + 120) 8 = true
  requestConn : s.mem.canRead (value s 1#5) 8 = true
  requestSpace : s.mem.canRead (value s 1#5 + 8) 8 = true
  connApart : Separated (value s 1#5) 8 (stackBase s) 96
  spaceApart : Separated (value s 1#5 + 8) 8 (stackBase s) 96
  valid : (s.mem.read64 (value s 1#5 + 8)).toNat < 3
  fits : (value s 0#5 + s.mem.read64 (value s 1#5)).toNat +
    (Quic.Space.Registered.result (s.mem.read64 (value s 1#5 + 8))).toNat < 2^64

structure NonemptySpaceOwned (base : Word) (snapshot : ScanSnapshot) (s : State) (trailer : Word) : Prop where
  initial : AcknowledgedSpaceReady base s
  selected : value s 0#5 = snapshot.selectedSpace
  latest : s.mem.read64 (value s 19#5 + 2256) = snapshot.latestRTT
  smooth : s.mem.read64 (value s 19#5 + 2272) = snapshot.smoothRTT
  clock : s.mem.read64 (value s 27#5 + 208) = snapshot.now
  prepared : ∀ a, a.sp = s.sp →
    a.mem = s.mem.write64 (snapshot.selectedSpace + 56) unset →
    value a 21#5 = snapshot.selectedSpace → value a 25#5 = s.mem.read64 (snapshot.selectedSpace + 16) →
    (∀ r : BitVec 5, r ∈ [19#5, 20#5, 27#5] → value a r = value s r) →
    ScanEntryData snapshot a ∧ ScanEntryOwned base snapshot a trailer

/-- End-to-end fetched proof for the ARM64 nonempty ACK partition, conditional
on the specified retirement call and the byte-level ownership premises. -/
theorem nonempty_detector_fetched (base : Word) (snapshot : ScanSnapshot) (s : State) (trailer : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base 0)
    (entry : DetectorEntryOwned base s)
    (spaceOwned :
      let conn := value s 0#5 + s.mem.read64 (value s 1#5)
      let space := s.mem.read64 (value s 1#5 + 8)
      let relative := Quic.Space.Registered.result space
      let sp := stackBase s
      ∀ a, a.sp = sp →
        a.mem = ((saveRegisters s).write64 (sp + 112) space).write64 (sp + 120) relative →
        value a 0#5 = conn + relative → value a 19#5 = conn → value a 20#5 = space →
        value a 27#5 = value s 0#5 → NonemptySpaceOwned base snapshot a trailer)
    (nonempty : snapshot.input.occupied ≠ [])
    (stepOwned : ∀ i t slot, ScanInvariant base snapshot i t → snapshot.input.occupied[i]? = some slot →
      ScanStepReady base snapshot i t slot)
    (finalCount : ∀ t, ScanInvariant base snapshot snapshot.input.occupied.length t →
      t.mem.canRead (snapshot.connection + 2216) 8 = true)
    (historyOrdered : snapshot.input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : (prefixResult snapshot.input snapshot.input.occupied.length).lost.Pairwise
      (fun a b => a.timeSent ≤ b.timeSent))
    (tail : ∀ a t, a.sp = stackBase s → ScanDispatch base snapshot a t → CongestionTailOwned base t) :
    ∃ (a b t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      a.pc = addr base 20 ∧ a.sp = stackBase s ∧ ScanDispatch base snapshot a b ∧
      t.mem = afterPersistent (afterNewReno b) snapshot.connection (stackBase s) ∧
      t.pc = t.mem.read64 (stackBase s + 8) ∧ t.sp = s.sp ∧
      t.status = .Running ∧ value t 0#5 = 0 ∧
      value t 29#5 = t.mem.read64 (stackBase s) ∧ value t 30#5 = t.mem.read64 (stackBase s + 8) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
        value t r = t.mem.read64 (stackBase s + BitVec.ofNat 64 (16 + 8 * (r.toNat - 19))) := by
  obtain ⟨a, eA, runA, aPC, aSP, aRunning, aImage, aMem, aSelected, aConn, aSpace, aBase⟩ :=
    selected_space_entry base s image running pc entry.aligned entry.frame entry.leafImage entry.leafFrame
      entry.savedWritable entry.writeIndex entry.readIndex entry.writeResult entry.readResult entry.requestConn
      entry.requestSpace entry.connApart entry.spaceApart entry.valid entry.fits
  have owned := spaceOwned a aSP aMem aSelected aConn aSpace aBase
  obtain ⟨b, t, eB, eT, runB, dispatch, runT, mem, ret, stack, live, status, fp, lr, saved⟩ :=
    nonempty_loss_detection_return base snapshot a trailer aImage aRunning aPC owned.initial owned.selected
      owned.latest owned.smooth owned.clock owned.prepared nonempty stepOwned finalCount historyOrdered
      lostOrdered (tail a · aSP ·)
  rw [aSP] at mem ret stack fp lr saved
  have stackEq : stackBase s + 176 = s.sp := BitVec.sub_add_cancel _ _
  rw [stackEq] at stack
  exact ⟨a, b, t, _, fetchedAppend base s a t eA _ runA (fetchedAppend base a b t eB eT runB runT),
    aPC, aSP, dispatch, mem, ret, stack, live, status, fp, lr, saved⟩


end Quic.DetectLoss.ARM64
