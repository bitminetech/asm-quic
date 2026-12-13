import Proofs.QuicRecvPNRISCV64Run

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 650000

theorem insertImageMatches (g : Guest) (i : Nat) (legal : (machineCount g).toNat ≤ 12)
    (active : i ≤ (machineCount g).toNat) :
    insertRunImage g i (entryBytes g) =
      Quic.RangeInsert.memoryAfter (entryBytes g) g.layout.space.base.toNat (machineCount g).toNat i
        (UInt64.ofBitVec (machinePacket g)) := by
  have valid : Quic.RangeInsert.valid (machineCount g).toNat i := ⟨legal,active⟩
  unfold insertRunImage Quic.RangeInsert.memoryAfter
  by_cases full : i = 12
  · have no : ¬ (Quic.RangeInsert.valid (machineCount g).toNat i ∧ i < Quic.RangeInsert.capacity) := by
      unfold Quic.RangeInsert.capacity
      omega
    rw [if_pos full]
    funext q
    rw [if_neg no]
  · have short : i < Quic.RangeInsert.capacity := by unfold Quic.RangeInsert.capacity; omega
    have sized : i + (insertCursor g - i) = insertCursor g := by unfold insertCursor; omega
    rw [if_neg full]
    funext q
    rw [if_pos ⟨valid,short⟩, insertionTailAt _ _ _ _ _ _ _ _ sized]
    have n : Quic.RangeInsert.nextCount (machineCount g).toNat i = insertCursor g + 1 := by
      simp only [Quic.RangeInsert.nextCount, valid, if_true, insertCursor, Quic.RangeInsert.capacity]
      omega
    rw [n]
    rfl

theorem removeImageMatches (g : Guest) (mem : ByteMemory) (i : Nat) (legal : (machineCount g).toNat ≤ 12)
    (active : i < (machineCount g).toNat) :
    removalTailImage g.layout.space.base.toNat (machineCount g).toNat i ((machineCount g).toNat - i - 1) mem =
      Quic.RangeRemove.memoryAfter mem g.layout.space.base.toNat (machineCount g).toNat i := by
  have valid : (machineCount g).toNat ≤ Quic.RangeRemove.capacity ∧ i < (machineCount g).toNat := ⟨legal,active⟩
  have ok : Quic.RangeRemove.status (machineCount g).toNat i = 0 := by simp [Quic.RangeRemove.status,valid]
  have count : Quic.RangeRemove.nextCount (machineCount g).toNat i = (machineCount g).toNat - 1 := by
    simp [Quic.RangeRemove.nextCount,ok]
  funext q
  rw [Quic.RangeRemove.memoryAfter, if_pos ok, count, removalTailAt,
    show i + ((machineCount g).toNat - i - 1) = (machineCount g).toNat - 1 by omega]
  rfl

def selectedRanges (g : Guest) (u : Update) : List Range :=
  (u.record (machinePacket g).toNat (machineRanges g)).take capacity

theorem recordedOutcome {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) :
    outcome model g = .recorded (seenAction (bodyAction g))
      (if seenAction (bodyAction g) then machineRanges g else selectedRanges g (bodyAction g)) := by
  change Quic.RecvPN.result (entryBytes g) g.layout.space.base.toNat g.layout.packet.base.toNat = _
  simp only [Quic.RecvPN.result, countOffset]
  have countArg : receive (machineCount g).toNat (machineRanges g) (machinePacket g).toNat =
      receive (machineRanges g).length (machineRanges g) (machinePacket g).toNat :=
    congrArg (fun n => receive n (machineRanges g) (machinePacket g).toNat) (rangesLength g).symm
  rw [← initialCount loaded, ← initialPacket loaded]
  change receive (machineCount g).toNat (machineRanges g) (machinePacket g).toNat = _
  rw [countArg, receive_selected (canonicalRanges loaded legal),
    if_neg (by rw [rangesLength]; exact Nat.not_lt.mpr legal), ← agrees loaded legal]
  cases bodyAction g <;> simp [seenAction, selectedRanges]

theorem rejectedOutcome {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (invalid : 12 < (machineCount g).toNat) : outcome model g = .invalid := by
  change Quic.RecvPN.result (entryBytes g) g.layout.space.base.toNat g.layout.packet.base.toNat = _
  simp only [Quic.RecvPN.result, countOffset]
  rw [← initialCount loaded]
  simp [receive,capacity,invalid]

theorem originalEncoding {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) :
    Encodes (entryBytes g) g.layout.space.base.toNat (machineRanges g) := by
  unfold Encodes
  symm
  apply encodingExt
  · intro a inside
    have lane : a - (g.layout.space.base.toNat + 72) < 8 := by
      unfold countAt at inside
      omega
    rw [rangesLength, initialCount loaded, readWordByte _ _ _ lane]
    congr 1
    unfold countAt at inside
    omega
  · intro j k active lane
    unfold rangeByte
    have r0 := (rangeWordsAt loaded legal active).1
    have r1 := (rangeWordsAt loaded legal active).2
    have idx : j < 12 := by rw [rangesLength] at active; omega
    rw [r0,r1]
    unfold lowerWord upperWord
    rw [wordReadBytes g g.machine (slot g j) (by
      simpa only [addr,BitVec.add_zero] using slotNoWrap loaded j 0 idx (Or.inl rfl)),
      wordReadBytes g g.machine _ (slotNoWrap loaded j 8 idx (Or.inr rfl)),
      slotsZero loaded j idx, slotsAddress loaded j 8 idx (by decide)]
    by_cases low : k < 8
    · rw [if_pos low, readWordByte _ _ _ low]
      rfl
    · rw [if_neg low, readWordByte _ _ _ (by omega)]
      congr 1
      omega
  · intro a _ _
    rfl

theorem actionRefines {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) (u : Update) (bounded : ActionBound g u) :
    actionImage g u = if seenAction u then entryBytes g else
      rangeImage (entryBytes g) g.layout.space.base.toNat (selectedRanges g u) := by
  have lens := rangesLength g
  have cap : (machineRanges g).length ≤ capacity := lens.symm ▸ legal
  have enc := originalEncoding loaded legal
  cases u with
  | duplicate => rfl
  | lower i =>
    have idx : i < (machineRanges g).length := by rw [lens]; exact bounded
    change lowerImage g (entryBytes g) i (machinePacket g).toNat =
      rangeImage _ _ ((modifyRanges _ i _ false).take capacity)
    rw [List.take_of_length_le (by simpa [modifyRanges] using cap)]
    simpa [lowerImage] using modifyImage (entryBytes g) g.layout.space.base.toNat i (machinePacket g).toNat false
      (machineRanges g) enc idx
  | raise i =>
    have idx : i < (machineRanges g).length := by rw [lens]; exact bounded
    change raiseImage g i = rangeImage _ _ ((modifyRanges _ i _ true).take capacity)
    rw [List.take_of_length_le (by simpa [modifyRanges] using cap)]
    exact modifyImage (entryBytes g) g.layout.space.base.toNat i (machinePacket g).toNat true (machineRanges g) enc idx
  | insert i =>
    have idx : i ≤ (machineRanges g).length := by rw [lens]; exact bounded
    change insertRunImage g i (entryBytes g) = rangeImage _ _ (insertRanges _ i _)
    rw [insertImageMatches g i legal bounded, ← lens]
    exact insertImage (entryBytes g) g.layout.space.base.toNat i (UInt64.ofBitVec (machinePacket g)) _ enc idx cap
  | bridge i =>
    have next : i + 1 < (machineRanges g).length := by rw [lens]; exact bounded
    change bridgeImageRV g i = rangeImage _ _ (((Update.bridge i).record _ _).take capacity)
    rw [List.take_of_length_le]
    · have nextWord := (rangeWordsAt loaded legal next).1
      unfold bridgeImageRV lowerImage
      rw [removeImageMatches _ _ _ legal bounded, ← nextWord, ← lens]
      exact bridgeImage (entryBytes g) g.layout.space.base.toNat i (machineRanges g) enc next cap
    · rw [bridgeRanges_eq _ _ _ next]
      simp [List.length_eraseIdx, modifyRanges, next]
      omega

theorem exactMemory {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (validAction : legalCount g → ActionBound g (bodyAction g)) :
    receiverImage g = memoryAfter (entryBytes g) g.layout.space.base.toNat g.layout.seen.base.toNat (outcome model g) := by
  funext q
  by_cases legal : (machineCount g).toNat ≤ 12
  · have yes : legalCount g = true := by simp [legalCount,legal]
    rw [recordedOutcome loaded legal, receiverImage, if_pos yes, actionRefines loaded legal _
      (validAction (by rw [yes]))]
    cases duplicate : seenAction (bodyAction g)
    · rw [rangeImageSpec]
      rfl
    · rfl
  · have no : legalCount g = false := by simp [legalCount,legal]
    rw [rejectedOutcome loaded (by omega),receiverImage,if_neg (by rw [no]; decide)]
    rfl

theorem executionRefines : Across model (fun _ g _ _ t => Refines model g t) := by
  intro l g es cs t loaded run a outside
  have proof := (modelRun loaded run).2.2.2.2.2
  have h := proof.bytes a.toNat a.isLt
  have ptr : BitVec.ofNat 64 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
  rw [ptr] at h
  have equation := h outside
  rw [exactMemory loaded proof.validAction] at equation
  change liveByte t t.machine a = (memoryAfter (entryBytes g) g.layout.space.base.toNat
    g.layout.seen.base.toNat (outcome model g) a.toNat).toBitVec
  obtain ⟨u,rfl,_⟩ := run
  have h := congrArg UInt8.toBitVec equation
  simpa only [bytesAt,ptr,UInt8.toBitVec_ofBitVec] using h

end Quic.RecvPN.RISCV64
