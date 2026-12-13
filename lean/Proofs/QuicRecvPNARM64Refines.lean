import Proofs.QuicRecvPNARM64CoreBytes

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem planBounds (s : Guest) :
    (recvPlan s).2 ≠ .advance ∧ ((recvPlan s).2 ≠ .last → (recvPlan s).1 < (machineRanges s).length) := by
  have h := walkPlanBounds (machinePacket s) 0 ((machineRanges s).map rangeWords)
  simpa only [Nat.zero_add, List.length_map] using h

theorem planLastLength {s : Guest} (action : (recvPlan s).2 = .last) :
    (recvPlan s).1 = (machineRanges s).length := by
  have h := planLast (machinePacket s) 0 ((machineRanges s).map rangeWords) action
  simpa only [Nat.zero_add, List.length_map] using h

theorem selectAtLast {s : Guest} (action : (recvPlan s).2 = .last) :
    fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) =
      .insert (machineRanges s).length := by
  change fromPlan _ _ ((recvPlan s).1, (recvPlan s).2) = _
  rw [action, planLastLength action]
  rfl

theorem selectAtLower {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (legal : (machineCount s).toNat ≤ 12) (action : (recvPlan s).2 = .lower) :
    (BridgeAt s (recvPlan s).1 →
        fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) = .bridge (recvPlan s).1) ∧
    (¬ BridgeAt s (recvPlan s).1 →
        fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) = .lower (recvPlan s).1) := by
  let i := (recvPlan s).1
  have adjacent (next : i+1 < (machineRanges s).length) :
      (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) + 1 =
        machinePacket s) ↔ (machineRanges s)[i+1].hi + 1 = (machinePacket s).toNat := by
    have canon : Canonical (machineRanges s) := by
      unfold machineRanges
      rw [readCountBytes]
      exact loaded.valid.2 (by rw [← readCountBytes]; exact legal)
    have high := (canon.1 _ (List.getElem_mem next)).2
    have word := (activeRangeWords loaded next).2
    have finite : (machineRanges s)[i+1].hi + 1 < 2^64 := by unfold pnLimit at high; omega
    have value :
        (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) + 1).toNat =
          (machineRanges s)[i+1].hi + 1 := by
      rw [BitVec.toNat_add, word]
      change ((machineRanges s)[i+1].hi + 1) % (2^64) = _
      rw [Nat.mod_eq_of_lt finite]
    exact ⟨fun h => value.symm.trans (congrArg BitVec.toNat h), fun h => BitVec.eq_of_toNat_eq (value.trans h)⟩
  change (_ → fromPlan _ _ (i, (recvPlan s).2) = _) ∧
    (_ → fromPlan _ _ (i, (recvPlan s).2) = _)
  rw [action]
  constructor
  · intro br
    have next : i+1 < (machineRanges s).length := by rw [rangeLength]; exact br.1
    simp only [fromPlan, List.getElem?_eq_getElem next, if_pos ((adjacent next).mp br.2), i]
  · intro notBridge
    by_cases next : i+1 < (machineRanges s).length
    · have separated : ¬ (machineRanges s)[i+1].hi + 1 = (machinePacket s).toNat := by
        intro h
        exact notBridge ⟨by rw [← rangeLength]; exact next, (adjacent next).mpr h⟩
      simp only [fromPlan, List.getElem?_eq_getElem next, if_neg separated, i]
    · simp only [fromPlan, List.getElem?_eq_none (Nat.le_of_not_lt next), i]

def selectedRanges (s : Guest) : List Range :=
  ((fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s)).record
    (machinePacket s).toNat (machineRanges s)).take capacity

theorem freshOutcome {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (legal : (machineCount s).toNat ≤ 12)
    (fresh : (recvPlan s).2 ≠ .duplicate) :
    outcome (model os) s = .recorded false (selectedRanges s) := by
  have selected : select (machinePacket s).toNat (machineRanges s) ≠ .duplicate := by
    rw [← recvPlanReference loaded legal]
    cases h : recvPlan s with
    | mk i action =>
      cases action <;> try simp_all [fromPlan]
      split
      · split <;> simp
      · simp
  have canon := loaded.valid.2 (readCountBytes s ▸ legal)
  change Canonical (decode (entryBytes s) s.layout.space.base.toNat _) at canon
  rw [← readCountBytes] at canon
  change Quic.RecvPN.result (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat = _
  unfold Quic.RecvPN.result
  rw [← readCountBytes, ← readPacketBytes]
  change receive (machineCount s).toNat (machineRanges s) (machinePacket s).toNat = _
  rw [← rangeLength s, receive_selected (show Canonical (machineRanges s) from canon),
    if_neg (by rw [rangeLength]; exact Nat.not_lt.mpr legal), if_neg selected]
  simp only [selectedRanges, recvPlanReference loaded legal]

theorem coreRefines {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (legal : (machineCount s).toNat ≤ 12)
    (fresh : (recvPlan s).2 ≠ .duplicate) {core : Memory} (effect : RouteResult l s core)
    (a : Address) (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    memoryBytes core a.toNat =
      rangeImage (entryBytes s) s.layout.space.base.toNat (selectedRanges s) a.toNat := by
  have bounds := planBounds s
  have cap : (machineRanges s).length ≤ capacity := (rangeLength s).symm ▸ legal
  unfold selectedRanges
  cases action : (recvPlan s).2 with
  | advance => exact False.elim (bounds.1 action)
  | duplicate => exact False.elim (fresh action)
  | last =>
    rw [selectAtLast action]
    rw [RouteResult, action] at effect
    rw [rangeLength]
    exact insertCore loaded effect (Nat.le_refl _) legal a outside
  | insert =>
    change _ = rangeImage _ _
      (((fromPlan _ _ ((recvPlan s).1, (recvPlan s).2)).record _ _).take _) _
    rw [action]
    have idx := bounds.2 (by rw [action]; decide)
    rw [rangeLength] at idx
    rw [RouteResult, action] at effect
    exact insertCore loaded effect (by omega) legal a outside
  | raise =>
    change _ = rangeImage _ _
      (((fromPlan _ _ ((recvPlan s).1, (recvPlan s).2)).record _ _).take _) _
    rw [action]
    rw [RouteResult, action] at effect
    change _ = rangeImage _ _
      ((modifyRanges (machineRanges s) (recvPlan s).1 (machinePacket s).toNat true).take _) _
    rw [List.take_of_length_le (by simpa [modifyRanges] using cap), effect]
    exact directWordCore loaded (bounds.2 (by rw [action]; decide)) legal true _ a outside
  | lower =>
    rw [RouteResult, action] at effect
    rcases effect with ⟨noBridge, eq⟩ | ⟨bridge, q, x, args, pre, count, idx, eq⟩
    · rw [(selectAtLower loaded legal action).2 noBridge]
      change _ = rangeImage _ _
        ((modifyRanges (machineRanges s) (recvPlan s).1 (machinePacket s).toNat false).take _) _
      rw [List.take_of_length_le (by simpa [modifyRanges] using cap), eq, lowerWordMemory]
      have h := directWordCore loaded (bounds.2 (by rw [action]; decide)) legal false (machinePacket s) a outside
      simpa only [Bool.false_eq_true, if_false, BitVec.add_zero] using h
    · have next : (recvPlan s).1+1 < (machineRanges s).length := by rw [rangeLength]; exact bridge.1
      rw [(selectAtLower loaded legal action).1 bridge, List.take_of_length_le]
      · exact bridgeCore loaded args pre count idx eq next legal a outside
      · rw [bridgeRanges_eq _ _ _ next]
        simp [List.length_eraseIdx, modifyRanges, next]
        omega

theorem freshRefines {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t)
    (legal : (machineCount s).toNat ≤ 12) (fresh : (recvPlan s).2 ≠ .duplicate) :
    Refines (model os) s t := by
  obtain ⟨_, _, actual, ran, _, _, _, _, _, _, _, _, _, _, core, effect, written⟩ :=
    legalExecution loaded legal
  have eq := (deterministic run.2.2 ran).2.2
  intro a outside
  rw [freshOutcome loaded legal fresh, rangeImageSpec]
  change t.machine.mem.read8 a =
    (if s.layout.seen.base.toNat ≤ a.toNat ∧ a.toNat < s.layout.seen.base.toNat + 8 then
      byteOf 0 (a.toNat - s.layout.seen.base.toNat)
    else rangeImage (entryBytes s) s.layout.space.base.toNat (selectedRanges s) a.toNat).toBitVec
  rw [eq, written, if_neg fresh, writeWordByte _ _ _ _ (seenLimit loaded)]
  split
  · rfl
  · rw [← coreRefines loaded legal fresh effect a outside, memoryBytes,
      BitVec.ofNat_toNat, UInt8.toBitVec_ofBitVec]
    rfl

theorem executionRefines (os : OS) :
    Across (model os) (fun _ s _ _ t => Refines (model os) s t) := by
  intro l s es cs t loaded run
  by_cases legal : (machineCount s).toNat ≤ 12
  · by_cases duplicate : (recvPlan s).2 = .duplicate
    · exact duplicateRefines loaded run legal duplicate
    · exact freshRefines loaded run legal duplicate
  · exact invalidRefines loaded run (Nat.lt_of_not_ge legal)

end Quic.RecvPN.ARM64
