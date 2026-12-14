import Expected.QuicSetLossTimerRFCRISCV64Access
import Proofs.QuicPTOPeriodUncappedRISCV64Equal

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open Quic.PTOPeriod (Word Event smoothOffset varianceOffset delayOffset countOffset)
open Quic.Space.Registered (result)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def SafeTrace (sp conn clock : Word) (xs : List Event) : Prop :=
  ∀ e ∈ xs, BoundedEvent sp conn clock e

private theorem SafeTrace.append (a : SafeTrace sp conn clock xs) (b : SafeTrace sp conn clock ys) :
    SafeTrace sp conn clock (xs ++ ys) := by
  intro e member
  rcases List.mem_append.mp member with first | second
  · exact a e first
  · exact b e second

private theorem safeCons : SafeTrace sp conn clock (e :: rest) ↔
    BoundedEvent sp conn clock e ∧ SafeTrace sp conn clock rest := by
  constructor
  · intro safe
    exact ⟨safe e (by simp), fun x h => safe x (by simp [h])⟩
  · intro ⟨head, tail⟩ x member
    rcases List.mem_cons.mp member with rfl | there
    · exact head
    · exact tail x there

private theorem safeNil : SafeTrace sp conn clock [] := by
  intro e member
  cases member

private theorem safeAppend : SafeTrace sp conn clock (xs ++ ys) ↔
    SafeTrace sp conn clock xs ∧ SafeTrace sp conn clock ys := by
  constructor
  · intro h
    exact ⟨fun e member => h e (List.mem_append_left _ member),
      fun e member => h e (List.mem_append_right _ member)⟩
  · exact fun h => h.1.append h.2

private theorem plain (pc : Word) : SafeTrace sp conn clock [(pc, none, none)] := by
  simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]

private theorem stackSlotMember (sp : Word) (i : Fin 5) : stackSlot sp i ∈ stackWords sp := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases cases with h | h | h | h | h <;> simp [stackSlot, stackWords, h]

private theorem entrySafe (base sp conn clock : Word) : SafeTrace sp conn clock (entryTrace base sp) := by
  unfold entryTrace
  refine ((plain base).append ?_).append ?_
  · intro e member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    simp [BoundedEvent, AccessFits, WriteSlots, stackSlotMember]
  · simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, WriteSlots, stackWords]

private theorem finishSafe (base sp conn clock : Word) : SafeTrace sp conn clock (finishTrace base conn sp) := by
  unfold finishTrace restoreTailTrace
  apply SafeTrace.append
  · simp [safeCons, safeNil, BoundedEvent, AccessFits, WriteSlots, lossTimerOffset]
  ·
    apply SafeTrace.append
    · intro e member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      simp [BoundedEvent, AccessFits, ReadSlots, stackSlotMember]
    · simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]

private theorem slotReadKnown (conn : Word) (kind : Space) :
    result kind.id + conn + 56 ∈ connectionReadSlots conn ∧
    result kind.id + conn + 488 ∈ connectionReadSlots conn ∧
    result kind.id + conn + 64 ∈ connectionReadSlots conn := by
  cases kind <;> simp [Space.id, result, connectionReadSlots, spaceBase, Space.layout,
    Quic.Space.offset, Quic.Space.PacketNumberSpace.index, Quic.Space.Registered.decodeIndex, spaceLossOffset, spaceFlightOffset, spaceSentOffset, BitVec.add_comm]

private theorem spaceReads (base sp : Word) (probe : Bool) :
    SafeTrace sp conn clock (if probe then probeLookupTrace base sp else lossIterationLeafTrace base sp) := by
  cases probe <;> simp [safeCons, safeNil, probeLookupTrace, lossIterationLeafTrace, Quic.Space.Registered.trace,
    BoundedEvent, AccessFits, ReadSlots, WriteSlots, stackWords]

private theorem lookupWrites (base sp : Word) (probe : Bool) :
    SafeTrace sp conn clock (lookupSetupTrace base sp probe) := by
  simp [safeCons, safeNil, safeAppend, lookupSetupTrace, BoundedEvent, AccessFits, WriteSlots, stackWords]

private theorem lossSafe (base sp conn clock : Word) (kind : Space) (previous candidate : Word) :
    SafeTrace sp conn clock (publicLossIteration base sp conn kind.id previous candidate) := by
  unfold publicLossIteration
  refine ((((lookupWrites base sp false).append (plain _)).append (spaceReads base sp false)).append ?_).append ?_
  · have slot := (slotReadKnown conn kind).1
    simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, stackWords, readSlots] <;> (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl slot))))))))))
  · unfold lossSelectTrace
    split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]

private theorem lossScanSafe (base sp conn clock : Word) (r : Recovery) :
    SafeTrace sp conn clock (publicLossScan base sp conn r) :=
  ((lossSafe base sp conn clock .initial unset _).append
    (lossSafe base sp conn clock .handshake _ _)).append (lossSafe base sp conn clock .application _ _)

private theorem lossGateSafe (base sp conn clock : Word) (r : Recovery) :
    SafeTrace sp conn clock (lossGateTrace base conn (lossMinimum r) r.state) := by
  unfold lossGateTrace
  split
  · simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]
  · simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, readSlots, connectionReadSlots, stateOffset]

private theorem ptoSafe (schedule : ptoSchedule base sp conn r kind xs) :
    SafeTrace sp conn clock xs := by
  obtain ⟨ctx, _, connEq, input, output, _, rfl⟩ := schedule
  intro event member
  obtain ⟨reads, writes⟩ := Quic.PTOPeriodUncapped.RISCV64.trace_access ctx event member
  refine ⟨?_, ?_⟩
  · intro a access
    obtain ⟨width, slot⟩ := reads a access
    refine ⟨width, ?_⟩
    simp only [connEq, input] at slot
    rcases slot with h | h | h | h | h <;>
      simp [h, ReadSlots, stackWords, readSlots, connectionReadSlots, Quic.PTOPeriodUncapped.smoothOffset,
        Quic.PTOPeriodUncapped.varianceOffset, Quic.PTOPeriodUncapped.delayOffset, Quic.PTOPeriodUncapped.countOffset,
        smoothOffset, varianceOffset, delayOffset, countOffset]
  · intro a access
    have addr := writes a access
    simp [addr, output, WriteSlots, stackWords]

private theorem periodSafe (h : periodSchedule base sp conn clock r kind fallback xs) :
    SafeTrace sp conn clock xs := by
  obtain ⟨leaf, scheduled, rfl⟩ := h
  have opening : SafeTrace sp conn clock (periodPrefix base sp fallback) := by
    simp [safeCons, safeNil, safeAppend, periodPrefix, periodSetupTrace, BoundedEvent, AccessFits, WriteSlots, stackWords]
  refine (opening.append (ptoSafe scheduled)).append ?_
  unfold periodSuffix
  refine ((?_ : SafeTrace sp conn clock (periodValueTrace base sp _ fallback)).append ?_).append ?_
  · unfold periodValueTrace
    split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, stackWords, readSlots]
  · have slot := (slotReadKnown conn kind).2.2
    cases fallback <;> simp [safeCons, safeNil, safeAppend, originTrace, BoundedEvent, AccessFits, ReadSlots, stackWords, readSlots] <;> (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl slot))))))))))
  · simp only [deadlineAddTrace]
    split <;> split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]

private theorem probeSafe (h : probeSchedule base sp conn clock prev r kind xs) :
    SafeTrace sp conn clock xs := by
  have opening : SafeTrace sp conn clock (probePrefix base sp conn r kind) := by
    unfold probePrefix
    refine ((((lookupWrites base sp true).append (plain _)).append (spaceReads base sp true)).append ?_).append ?_
    · have slot := (slotReadKnown conn kind).2.1
      simp [safeCons, safeNil, safeAppend, probeReadTrace, BoundedEvent, AccessFits, ReadSlots, stackWords, readSlots] <;> (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl slot))))))))))
    · unfold probeGateTrace
      split
      · simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]
      · split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, readSlots, connectionReadSlots, flagsOffset]
  have advance : SafeTrace sp conn clock (probeAdvanceTrace base) := by
    simp [safeCons, safeNil, safeAppend, probeAdvanceTrace, BoundedEvent, AccessFits]
  unfold probeSchedule at h
  split at h
  · subst xs
    exact opening.append advance
  · obtain ⟨period, scheduled, rfl⟩ := h
    refine ((opening.append (periodSafe scheduled)).append ?_).append advance
    unfold probeUpdateTrace
    split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits]

private theorem scanSafe (h : probeScanSchedule base sp conn clock r xs) :
    SafeTrace sp conn clock xs := by
  obtain ⟨a, b, c, pa, pb, pc, rfl⟩ := h
  exact ((probeSafe pa).append (probeSafe pb)).append (probeSafe pc)

private theorem antiSafe (h : antiSchedule base sp conn clock
    (result Space.application.id + conn) prev i xs) : SafeTrace sp conn clock xs := by
  have initial : SafeTrace sp conn clock
      (antiGateTrace base conn (result Space.application.id + conn) prev i) := by
    unfold antiGateTrace antiFlightTrace antiRoleTrace antiAckTrace
    simp only [safeAppend]
    repeat' split
    all_goals simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, readSlots,
      connectionReadSlots, roleOffset, flagsOffset, spaceBase, Space.layout, result, Space.id,
      Quic.Space.offset, Quic.Space.PacketNumberSpace.index, Quic.Space.Registered.decodeIndex,
      spaceFlightOffset, handshakeAckOffset, BitVec.add_comm, BitVec.add_assoc] <;>
      first | (right; right; bv_omega) | (right; right; repeat' right; bv_omega)
  unfold antiSchedule at h
  split at h
  · obtain ⟨period, scheduled, rfl⟩ := h
    exact (initial.append (periodSafe scheduled)).append (plain _)
  · subst xs
    exact initial

private theorem creditSafe (base sp conn clock : Word) (i : Inputs) :
    SafeTrace sp conn clock (creditTrace base conn i) := by
  unfold creditTrace creditPrefixTrace creditRunTrace
  simp only [safeAppend]
  repeat' split
  all_goals simp [safeCons, safeNil, safeAppend, BoundedEvent, AccessFits, ReadSlots, readSlots,
    receiveOffset, transmitOffset, connectionReadSlots, roleOffset, flagsOffset]

private theorem dispatchSafe (h : DispatchSchedule base sp conn clock i xs) :
    SafeTrace sp conn clock xs := by
  have first := (lossScanSafe base sp conn clock i.recovery).append (lossGateSafe base sp conn clock i.recovery)
  unfold DispatchSchedule at h
  dsimp only at h
  split at h
  · subst xs
    exact first
  · split at h
    · subst xs
      exact first.append (creditSafe base sp conn clock i)
    · obtain ⟨a, b, scan, fallback, rfl⟩ := h
      exact ((((first.append (creditSafe base sp conn clock i)).append (plain _)).append
        (scanSafe scan)).append (antiSafe fallback))

theorem timer_access_equal : TimerAccessExpected := by
  intro base sp conn clock r events scheduled event member
  obtain ⟨body, schedule, rfl⟩ := scheduled
  have bounded := (((entrySafe base sp conn clock).append (dispatchSafe schedule)).append
    (finishSafe base sp conn clock)) event member
  refine ⟨bounded, ?_⟩
  intro lease
  refine ⟨?_, ?_⟩
  · intro a access i index
    obtain ⟨width, slot⟩ := bounded.1 a access
    rw [width] at index
    rcases List.mem_append.mp slot with stack | payload
    · exact Or.inl (lease.stackReadable a.1 stack i index)
    · rcases List.mem_cons.mp payload with atClock | atConn
      · exact Or.inr (lease.buffers.reads a.1 (List.mem_cons.mpr (.inl atClock)) i index)
      · exact Or.inr (lease.buffers.readsRFC a.1 atConn i index)
  · intro a access i index
    obtain ⟨width, slot⟩ := bounded.2 a access
    rw [width] at index
    rcases List.mem_append.mp slot with stack | output
    · exact Or.inl (lease.stackWritable a.1 stack i index)
    · have atOutput : a.1 = conn + lossTimerOffset := by simpa using output
      rw [atOutput]
      exact Or.inr (lease.buffers.writeTimer i index)

end Quic.SetLossTimer.RFC9002.RISCV64
