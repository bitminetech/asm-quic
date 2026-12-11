import Expected.QuicSetLossTimerARM64Access

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (ptr eventAt)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private def Safe (f conn clock : Word) (trace : List Event) : Prop :=
  ∀ e ∈ trace, BoundedEvent f conn clock e

private theorem safeNil : Safe f conn clock [] := by simp [Safe]

private theorem safeCons : Safe f conn clock (event :: rest) ↔
    BoundedEvent f conn clock event ∧ Safe f conn clock rest := by
  simp only [Safe, List.mem_cons]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e m => h e (Or.inr m)⟩
  · intro ⟨head, tail⟩ e m
    rcases m with rfl | there
    · exact head
    · exact tail e there

private theorem safeAppend : Safe f conn clock (a ++ b) ↔ Safe f conn clock a ∧ Safe f conn clock b := by
  constructor
  · intro h
    exact ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · intro ⟨p, q⟩ e m
    exact (List.mem_append.mp m).elim (p e) (q e)

private theorem noop (pcs : List Word) : Safe f conn clock (pcs.map (fun p => (p, [], []))) := by
  intro e member
  obtain ⟨pc, _, rfl⟩ := List.mem_map.mp member
  simp [BoundedEvent]

private theorem connRead (slot : a ∈ connectionReadSlots conn) : (a, 8) ∈ ReadAreas f conn clock := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ slot, rfl⟩

private theorem clockRead : (clock, 8) ∈ ReadAreas f conn clock := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨clock, List.mem_cons_self, rfl⟩

private theorem prefixSafe (base : Word) (s : State) : Safe (frame s) conn clock (prefixTrace base s) := by
  simp [prefixTrace, safeCons, safeNil, BoundedEvent, WriteAreas, frameAreas]

private theorem tailSafe (base : Word) (s : State) : Safe (frame s) (ptr s 0) clock (commitTail base s) := by
  simp [commitTail, safeCons, safeNil, BoundedEvent, ReadAreas, WriteAreas, frameAreas]

private theorem lookupSafe (base f : Word) (scan : Scan) : Safe f conn clock (publicLookup scan base f) := by
  simp [publicLookup, safeCons, safeNil, BoundedEvent, WriteAreas, frameAreas]

private theorem lookupLeafSafe (base f : Word) : Safe f conn clock (stackSpaceTrace base f) := by
  simp [stackSpaceTrace, safeCons, safeNil, BoundedEvent, ReadAreas, WriteAreas, frameAreas]

private theorem lossSafe (base f : Word) (slot : a ∈ connectionReadSlots conn) :
    Safe f conn clock (publicLossRead base f a) := by
  have output : (f + 56#64, 8) ∈ ReadAreas f conn clock := List.mem_append_left _ (by simp [frameAreas])
  have packet : (a, 8) ∈ ReadAreas f conn clock := connRead slot
  simp [publicLossRead, safeCons, safeNil, BoundedEvent, output, packet]

private theorem lossAddress (conn : Word) (space : Space) :
    packetLossAddress conn space.id ∈ connectionReadSlots conn := by
  cases space <;> simp [packetLossAddress, Space.id, Quic.Space.Registered.result, connectionReadSlots,
    Quic.SetLossTimer.spaceBase, Space.layout, Quic.Space.offset, Quic.Space.PacketNumberSpace.index,
    Quic.Space.Registered.decodeIndex, spaceLossOffset, BitVec.add_assoc]

private theorem lossScanSafe (base : Word) (s : State) : Safe (frame s) (ptr s 0) clock (lossScanTrace base s) := by
  unfold lossScanTrace laterLossTrace
  simp only [safeAppend]
  exact ⟨⟨⟨⟨prefixSafe base s, lookupLeafSafe base _⟩, lossSafe base _ (lossAddress _ .initial)⟩,
    ⟨⟨lookupSafe base _ .loss, lookupLeafSafe base _⟩, lossSafe base _ (lossAddress _ .handshake)⟩⟩,
    ⟨⟨lookupSafe base _ .loss, lookupLeafSafe base _⟩, lossSafe base _ (lossAddress _ .application)⟩⟩

private theorem lossGateSafe (base f conn minimum state : Word) :
    Safe f conn clock (publicLossGate base conn minimum state) := by
  unfold publicLossGate
  split
  · simp [safeCons, safeNil, BoundedEvent]
  · have slot : (conn + stateOffset, 8) ∈ ReadAreas f conn clock :=
      connRead (by simp [connectionReadSlots])
    split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, slot]

private theorem eligibleSafe (base f conn packet flight idx flags : Word)
    (slot : packet + spaceFlightOffset ∈ connectionReadSlots conn) :
    Safe f conn clock (publicEligibility base f conn packet flight idx flags) := by
  have data : (packet + spaceFlightOffset, 8) ∈ ReadAreas f conn clock := connRead slot
  have flag : (conn + flagsOffset, 8) ∈ ReadAreas f conn clock :=
    connRead (by simp [connectionReadSlots])
  unfold publicEligibility
  split
  · simp [safeCons, safeNil, BoundedEvent, data,
      show (f + 56#64, 8) ∈ ReadAreas f conn clock from List.mem_append_left _ (by simp [frameAreas])]
  · split <;> split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, data, flag,
      show (f + 56#64, 8) ∈ ReadAreas f conn clock from List.mem_append_left _ (by simp [frameAreas])]

private theorem routeSafe (base f conn : Word) (w : Quic.PTOPeriod.PublicWords) :
    Safe f conn clock ((publicRouteTrace base conn w).map asEvent) := by
  have delay : (conn + delayOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  unfold publicRouteTrace
  split <;> simp [safeCons, safeNil, BoundedEvent, asEvent, eventAt, delay]

private theorem leafSafe (base f conn : Word) (w : Quic.PTOPeriod.PublicWords) :
    Safe f conn clock ((publicFullTrace base conn (f + 48) (f + 56) w).map asEvent) := by
  have input : (f + 48#64, 8) ∈ ReadAreas f conn clock := List.mem_append_left _ (by simp [frameAreas])
  have output : (f + 56#64, 8) ∈ WriteAreas f conn := List.mem_append_left _ (by simp [frameAreas])
  have variance : (conn + varianceOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have smooth : (conn + smoothOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have count : (conn + countOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  unfold publicFullTrace
  split
  · simp [publicInvalidTrace, safeCons, safeNil, BoundedEvent, asEvent, eventAt, input]
  split
  · simp [publicSuccessTrace, safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt,
      routeSafe, input, output, variance, smooth, count]
  · unfold publicOverflowTrace
    dsimp only
    split
    · simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input, variance]
    · split
      · simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input, variance, smooth]
      · split <;> split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input,
          variance, smooth, count, routeSafe]

private theorem computeSafe (base f conn clock origin : Word) (w : Quic.PTOPeriod.PublicWords) (v : Word)
    (path : ProbeCall)
    (readable : (origin, 8) ∈ ReadAreas f conn clock) :
    Safe f conn clock (publicProbeCompute path base f conn origin v w) := by
  have value : (f + 56#64, 8) ∈ ReadAreas f conn clock := List.mem_append_left _ (by simp [frameAreas])
  have saved : (f + 64#64, 8) ∈ ReadAreas f conn clock := List.mem_append_left _ (by simp [frameAreas])
  unfold publicProbeCompute
  apply safeAppend.mpr
  constructor
  · apply safeAppend.mpr
    constructor
    · apply safeAppend.mpr
      constructor
      · apply safeAppend.mpr
        constructor
        · simp [publicPeriodCall, safeCons, safeNil, BoundedEvent, WriteAreas, frameAreas]
        · exact leafSafe (clock := clock) (ptoBase base) f conn w
      · unfold publicPeriodReturn
        dsimp only
        split <;> simp [safeCons, safeNil, BoundedEvent, value]
    · cases path <;> simp [publicOrigin, safeCons, safeNil, BoundedEvent, readable, saved]
  · unfold computedDeadlineTrace
    dsimp only
    split <;> split <;> simp [safeCons, safeNil, BoundedEvent]

private theorem probeSafe (base f conn flags clock : Word) (r : Recovery) (space : Space) :
    Safe f conn clock (publicProbeSpace base f conn flags r space) := by
  have fields : Quic.SetLossTimer.spaceBase conn space + spaceFlightOffset ∈ connectionReadSlots conn ∧
      Quic.SetLossTimer.spaceBase conn space + spaceSentOffset ∈ connectionReadSlots conn := by
    cases space <;> simp [connectionReadSlots]
  unfold publicProbeSpace
  dsimp only
  simp only [safeAppend]
  refine ⟨⟨⟨lookupSafe base f .probe, lookupLeafSafe base f⟩,
    eligibleSafe _ _ _ _ _ _ _ fields.1⟩, ?_⟩
  split
  · simp [safeCons, safeNil, BoundedEvent]
  · exact safeAppend.mpr ⟨computeSafe _ _ _ _ _ _ _ _ (connRead fields.2), by simp [safeCons, safeNil, BoundedEvent]⟩

private theorem antiSafe (base f conn clock selected server flags : Word) (r : Recovery) :
    Safe f conn clock (publicAntiFinish base f conn clock selected server flags r) := by
  have gate : Safe f conn clock (publicAntiGate base conn selected server flags) := by
    have role : (conn + 16#64, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots, roleOffset])
    have flag : (conn + flagsOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
    unfold publicAntiGate
    split
    · simp [safeCons, safeNil, BoundedEvent]
    · split
      · simp [safeCons, safeNil, safeAppend, BoundedEvent, role]
      · split <;> simp [safeCons, safeNil, safeAppend, BoundedEvent, role, flag]
  unfold publicAntiFinish
  apply safeAppend.mpr
  refine ⟨gate, ?_⟩
  split
  · exact safeAppend.mpr ⟨computeSafe _ _ _ _ _ _ _ _ clockRead, by simp [safeCons, safeNil, BoundedEvent]⟩
  · exact safeNil

theorem timer_access_equal : TimerAccessExpected := by
  intro base s e member
  have before : Safe (frame s) (ptr s 0) (ptr s 1) (beforeCommit base s) := by
    unfold beforeCommit
    dsimp only
    simp only [safeAppend]
    refine ⟨⟨lossScanSafe base s, lossGateSafe _ _ _ _ _⟩, ?_⟩
    split
    · simp only [publicProbePart, safeAppend]
      exact ⟨⟨⟨probeSafe _ _ _ _ _ _ .initial, probeSafe _ _ _ _ _ _ .handshake⟩,
        probeSafe _ _ _ _ _ _ .application⟩, antiSafe _ _ _ _ _ _ _ _⟩
    · exact safeNil
  have bounded := (safeAppend.mpr ⟨before, tailSafe base s⟩) e member
  refine ⟨bounded, fun lease => ⟨?_, ?_⟩⟩
  · intro area read i inside
    have permitted := bounded.1 area read
    rcases List.mem_append.mp permitted with stack | buffer
    · exact .inl (lease.stackReadable area stack i inside)
    · obtain ⟨address, addresses, rfl⟩ := List.mem_map.mp buffer
      exact .inr (lease.buffers.reads address addresses i inside)
  · intro area write i inside
    have permitted := bounded.2 area write
    rcases List.mem_append.mp permitted with stack | output
    · exact .inl (lease.stackWritable area stack i inside)
    · have eq := List.mem_singleton.mp output
      subst area
      exact .inr (lease.buffers.writeTimer i inside)

theorem timer_public_trace : TimerPublicTraceExpected := by
  intro base s t stack conn clock recoveryEq
  have f : frame s = frame t := by simp [frame, stack]
  rw [conn, clock] at recoveryEq
  simp only [beforeCommit, lossScanTrace, prefixTrace, commitTail, f, conn, clock, recoveryEq]

end Quic.SetLossTimer.ARM64
