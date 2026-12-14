import Expected.QuicSetLossTimerRFCX86_64Access
import Proofs.QuicSetLossTimerRFCX86_64Public

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriodUncapped (PublicWords)
open Quic.PTOPeriodUncapped.X86_64
  (frontTrace smoothTrace failureTail delayPrefix delayedRoute countTrace backoffTrace successTail invalidTrace varianceTrace)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem safeNil : Safe r w [] := by simp [Safe]

private theorem safeCons : Safe r w (e :: tail) ↔
    (inGrant r e.2.1 ∧ inGrant w e.2.2) ∧ Safe r w tail := by
  constructor
  · intro h
    exact ⟨h _ (.head _), fun p hp => h _ (List.mem_cons_of_mem _ hp)⟩
  · rintro ⟨h,t⟩ p hp
    rcases List.mem_cons.mp hp with rfl | rest
    · exact h
    · exact t _ rest

private theorem safeAppend : Safe r w (a ++ b) ↔ Safe r w a ∧ Safe r w b := by
  constructor
  · intro h
    exact ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · rintro ⟨h,k⟩ p hp
    exact (List.mem_append.mp hp).elim (h p) (k p)

private theorem safeIte (p : Prop) [Decidable p] :
    Safe r w (if p then a else b) ↔ ((p → Safe r w a) ∧ (¬p → Safe r w b)) := by
  split <;> simp_all

private theorem periodAccess (base : Val) (s : Cpu) (anti : Bool) (ptr origin : Val)
    (words : PublicWords) (ok : reads s ptr) :
    Safe (reads s) (writes s)
      (publicPeriodSchedule base anti (s.regs.rsp - 56) s.regs.rdi ptr origin words) := by
  simp only [publicPeriodSchedule, publicPtoSchedule, callSchedule, statusSchedule,
    clampSchedule, invalidTrace, varianceTrace, frontTrace, smoothTrace, failureTail,
    delayPrefix, delayedRoute, countTrace, backoffTrace, successTail, List.map_cons, List.map_nil,
    safeIte, safeCons, safeAppend, safeNil, inGrant, ok, true_and, and_true, implies_true]
  simp [reads, writes, scratch, readSlotsForm, Quic.PTOPeriodUncapped.smoothOffset,
    Quic.PTOPeriodUncapped.varianceOffset, Quic.PTOPeriodUncapped.delayOffset,
    Quic.PTOPeriodUncapped.countOffset]

private theorem lookupAccess (base : Val) (s : Cpu) (mode : Bool) :
    Safe (reads s) (writes s) (publicLookup base (s.regs.rsp - 56) mode) ∧
    Safe (reads s) (writes s) (publicLookupLeaf base (s.regs.rsp - 56)) := by
  simp [publicLookup, publicLookupLeaf, safeCons, safeNil, reads, writes, inGrant, scratch]

private theorem lossAccess (base : Val) (s : Cpu) (slot prev loss : Val)
    (atSlot : reads s slot) : Safe (reads s) (writes s)
      (publicLossIteration base (s.regs.rsp - 56) slot prev loss) := by
  obtain ⟨before,leaf⟩ := lookupAccess base s false
  simp only [publicLossIteration, publicLossTail, safeAppend, before, leaf, safeCons, safeIte,
    inGrant, safeNil, atSlot, true_and, and_true, implies_true]
  simp [reads, scratch]

private theorem entryAccess (base : Val) (s : Cpu) :
    Safe (reads s) (writes s) (entrySchedule base s) := by
  unfold entrySchedule publicLossScan
  dsimp only
  simp only [safeAppend]
  refine ⟨?_, ⟨⟨lossAccess _ _ _ _ _ ?_,lossAccess _ _ _ _ _ ?_⟩,lossAccess _ _ _ _ _ ?_⟩⟩
  · simp [startSchedule, safeCons, inGrant, safeNil, writes, scratch]
  · change reads s (s.regs.rdi + 344#64 + 56#64)
    simp [reads, readSlotsForm, BitVec.add_assoc]
  · change reads s (s.regs.rdi + 840#64 + 56#64)
    simp [reads, readSlotsForm, BitVec.add_assoc]
  · change reads s (s.regs.rdi + 1336#64 + 56#64)
    simp [reads, readSlotsForm, BitVec.add_assoc]

private theorem probeAddresses (s : Cpu) (i : Fin 3) :
    reads s (probeSpace (atIndex (dispatchView s) i) + spaceFlightOffset) ∧
    reads s (probeSpace (atIndex (dispatchView s) i) + spaceSentOffset) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    have h := i.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hi with rfl | rfl | rfl <;>
    simp [reads, dispatchView, entryWorkspace, readSlotsForm, probeSpace, atIndex, BitVec.add_assoc,
      spaceFlightOffset, spaceSentOffset, Quic.Space.Registered.result, Quic.Space.offset,
      Quic.Space.Registered.decodeIndex, Quic.Space.PacketNumberSpace.index]

private theorem probeAccess (base : Val) (s : Cpu) (i : Fin 3) (minimum : Val) :
    Safe (reads s) (writes s) (probeIterationSchedule base (atMinimum (dispatchView s) i minimum)) := by
  let u := atMinimum (dispatchView s) i minimum
  obtain ⟨before,leaf⟩ := lookupAccess base s true
  obtain ⟨flight,sent⟩ := probeAddresses s i
  have period (x : Val) (args : PublicWords) : Safe (reads s) (writes s)
      (publicPeriodSchedule base false u.regs.rsp u.regs.rbx
        (probeSpace u + spaceSentOffset) x args) :=
    periodAccess base s false _ _ _ sent
  have gate : Safe (reads s) (writes s) (publicProbeGate base u.regs.rsp u.regs.rbx
      (probeSpace u) (u.mem.readSize .q (probeSpace u + spaceFlightOffset)) u.regs.rbp) := by
    have f : reads s (probeSpace u + spaceFlightOffset) := flight
    have g : reads s (u.regs.rbx + flagsOffset) := by
      change reads s (s.regs.rdi + 72)
      simp [reads,readSlotsForm]
    have h : reads s (u.regs.rsp + 8) := by
      change reads s (s.regs.rsp - 56 + 8)
      simp [reads,scratch]
    simp only [publicProbeGate, safeAppend, safeCons, safeIte, inGrant, safeNil, f, g, h,
      true_and, and_true, implies_true]
  change Safe _ _ (probeIterationSchedule base u)
  simp only [probeIterationSchedule, safeAppend, true_and, and_true]
  refine ⟨⟨⟨before,leaf,gate⟩,?_⟩,?_⟩
  · split
    · exact period _ _
    · exact safeNil
  · simp only [publicProbeAdvance, safeAppend, safeCons, safeIte, inGrant, safeNil,
      true_and, and_true, implies_true]

private theorem antiAccess (base : Val) (s : Cpu) (minimum : Val) :
    Safe (reads s) (writes s) (antiSchedule base (withMin (dispatchView s) minimum)) := by
  let u := withMin (dispatchView s) minimum
  have flight : reads s (u.regs.r13 + 488) := (probeAddresses s 2).1
  have gate : Safe (reads s) (writes s) (antiEvents base u) := by
    simp only [antiEvents, safeAppend, safeCons, safeIte, inGrant, safeNil, flight,
      true_and, and_true, implies_true]
    simp [u,withMin,dispatchView,entryWorkspace,reads,readSlotsForm]
  have origin : reads s (periodOriginAddress true u) := by
    change reads s (periodOriginAddress true (dispatchView s))
    rw [dispatchClock]
    simp [reads]
  change Safe _ _ (antiSchedule base u)
  unfold antiSchedule
  dsimp only
  apply safeAppend.mpr
  refine ⟨gate, ?_⟩
  split
  · apply safeAppend.mpr
    exact ⟨periodAccess base s true _ _ _ origin, by simp [safeCons, safeNil, inGrant]⟩
  · exact safeNil

theorem access_equal : AccessExpected := by
  intro base s
  have early : Safe (reads s) (writes s) (lossGateTrace base (dispatchView s)) := by
    simp [lossGateTrace, dispatchView, entryWorkspace, safeAppend, safeCons, safeIte,
      inGrant, safeNil, reads, readSlotsForm]
  have credit : Safe (reads s) (writes s) (amplificationTrace base (dispatchView s)) := by
    simp [amplificationTrace, creditPrefixTrace, creditBodyTrace, safeAppend, safeCons, safeIte,
      inGrant, safeNil, dispatchView, entryWorkspace, reads, readSlotsForm, receiveOffset, transmitOffset]
  have scan : Safe (reads s) (writes s) (probeScanSchedule base (dispatchView s)) := by
    simp only [probeScanSchedule, safeAppend, probeAccess, and_self]
  have dispatch : Safe (reads s) (writes s) (dispatchSchedule base (dispatchView s)) := by
    simp only [dispatchSchedule, safeAppend, safeCons, safeIte, early, credit, scan,
      antiAccess, inGrant, safeNil, true_and, and_true, implies_true]
  exact safeAppend.mpr ⟨safeAppend.mpr ⟨entryAccess base s,dispatch⟩,
    by simp [terminalTrace, safeCons, safeNil, inGrant, reads, writes, scratch]⟩

end Quic.SetLossTimer.RFC9002.X86_64
