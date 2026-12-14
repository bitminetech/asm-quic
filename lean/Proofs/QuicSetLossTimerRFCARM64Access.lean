import Expected.QuicSetLossTimerRFCARM64Access

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Area Event)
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
  exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ (List.mem_append_left _ slot), rfl⟩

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

private theorem lossGateSafe (base f conn minimum : Word) :
    Safe f conn clock (publicLossGate base conn minimum) := by
  unfold publicLossGate
  split
  · simp [safeCons, safeNil, BoundedEvent]
  · have slot : (conn + stateOffset, 8) ∈ ReadAreas f conn clock :=
      connRead (by simp [connectionReadSlots])
    simp [safeCons, safeNil, safeAppend, BoundedEvent, slot]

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

private theorem routeSafe (base f conn : Word) (w : Quic.PTOPeriodUncapped.PublicWords) :
    Safe f conn clock ((publicRouteTrace base conn w).map asEvent) := by
  have delay : (conn + Quic.PTOPeriodUncapped.delayOffset, 8) ∈ ReadAreas f conn clock :=
    connRead (show conn + delayOffset ∈ connectionReadSlots conn from by simp [connectionReadSlots])
  unfold publicRouteTrace
  split <;> simp [safeCons, safeNil, BoundedEvent, asEvent, eventAt, delay]

private theorem leafSafe (base f conn : Word) (w : Quic.PTOPeriodUncapped.PublicWords) :
    Safe f conn clock ((publicFullTrace base conn (f + 48) (f + 56) w).map asEvent) := by
  have input : (f + 48#64, 8) ∈ ReadAreas f conn clock := List.mem_append_left _ (by simp [frameAreas])
  have output : (f + 56#64, 8) ∈ WriteAreas f conn := List.mem_append_left _ (by simp [frameAreas])
  have variance : (conn + Quic.PTOPeriodUncapped.varianceOffset, 8) ∈ ReadAreas f conn clock :=
    connRead (show conn + varianceOffset ∈ connectionReadSlots conn from by simp [connectionReadSlots])
  have smooth : (conn + Quic.PTOPeriodUncapped.smoothOffset, 8) ∈ ReadAreas f conn clock :=
    connRead (show conn + smoothOffset ∈ connectionReadSlots conn from by simp [connectionReadSlots])
  have count : (conn + Quic.PTOPeriodUncapped.countOffset, 8) ∈ ReadAreas f conn clock :=
    connRead (show conn + countOffset ∈ connectionReadSlots conn from by simp [connectionReadSlots])
  unfold publicFullTrace
  split
  · simp [publicInvalidTrace, safeCons, safeNil, BoundedEvent, asEvent, eventAt, input]
  split
  · simp [publicSuccessTrace, safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt,
      routeSafe, input, output, variance, smooth, count]
  · unfold publicOverflowTrace
    dsimp only
    let spread := Quic.PTOPeriodUncapped.basePeriod w.variance
    let smoothWord := spread + w.smooth
    let total := smoothWord + if w.space = 2 then w.delay else 0
    by_cases first : w.variance >>> (62 : Nat) ≠ 0
    · rw [if_pos first]
      simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input, variance]
    · rw [if_neg first]
      by_cases second : smoothWord.toNat < spread.toNat
      · rw [if_pos second]
        simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input, variance, smooth]
      · rw [if_neg second]
        by_cases third : total.toNat < smoothWord.toNat
        · rw [if_pos third]
          simp [safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input, variance, smooth, routeSafe]
        · rw [if_neg third]
          by_cases small : 64 ≤ Quic.PTOPeriodUncapped.backoff w.count
          all_goals
            simp [small, safeCons, safeNil, safeAppend, BoundedEvent, asEvent, eventAt, input,
              variance, smooth, count, routeSafe]

private theorem computeSafe (base f conn clock origin : Word) (w : Quic.PTOPeriodUncapped.PublicWords) (v : Word)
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

private theorem rfcRead (slot : a ∈ readSlots conn) : (a, 8) ∈ ReadAreas f conn clock := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ slot, rfl⟩

private theorem creditSafe (base f conn server flags : Word) :
    Safe f conn clock (amplificationTrace base conn server flags) := by
  have role : (conn + roleOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have flagsOK : (conn + flagsOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have receive : (conn + receiveOffset, 8) ∈ ReadAreas f conn clock := rfcRead (by simp [readSlots])
  have transmit : (conn + transmitOffset, 8) ∈ ReadAreas f conn clock := rfcRead (by simp [readSlots])
  unfold amplificationTrace
  apply safeAppend.mpr
  constructor
  · unfold amplificationPrefixTrace
    split <;> simp [safeCons, safeNil, BoundedEvent, role, flagsOK]
  · split
    · exact safeNil
    · intro event member
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
      by_cases first : k = 0
      · simp [first, BoundedEvent, receive]
      · by_cases later : k = 4 <;> simp [first, later, BoundedEvent, transmit]

private theorem antiSafe (base f conn clock : Word) (i : Inputs) :
    Safe f conn clock (publicAntiPart base f conn clock i) := by
  have app : (Quic.SetLossTimer.spaceBase conn .application + spaceFlightOffset, 8)
      ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have ack : (Quic.SetLossTimer.spaceBase conn .handshake + handshakeAckOffset, 8)
      ∈ ReadAreas f conn clock := rfcRead (by simp [readSlots])
  have role : (conn + roleOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  have flags : (conn + flagsOffset, 8) ∈ ReadAreas f conn clock := connRead (by simp [connectionReadSlots])
  unfold publicAntiPart
  dsimp only
  apply safeAppend.mpr
  constructor
  · unfold publicAntiGate
    apply safeAppend.mpr
    constructor
    · simp [safeCons, safeNil, BoundedEvent, app]
    · split
      · unfold publicPeerGate
        simp only [safeAppend]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [safeCons, safeNil, BoundedEvent, role]
        · split <;> simp [safeCons, safeNil, BoundedEvent, flags]
        · split <;> simp [safeCons, safeNil, BoundedEvent, ack]
      · exact safeNil
  · split
    · simp only [safeAppend]
      exact ⟨⟨by simp [safeCons, safeNil, BoundedEvent], computeSafe _ _ _ _ _ _ _ _ clockRead⟩,
        by simp [safeCons, safeNil, BoundedEvent]⟩
    · exact safeNil

theorem leasedEvent (lease : MemoryLease f conn clock) (e : Event)
    (bounded : BoundedEvent f conn clock e) : AccessWithin lease e := by
  constructor
  · intro area read i inside
    have permitted := bounded.1 area read
    rcases List.mem_append.mp permitted with stack | buffer
    · exact .inl (lease.stackReadable area stack i inside)
    · obtain ⟨address, addresses, rfl⟩ := List.mem_map.mp buffer
      rcases List.mem_cons.mp addresses with rfl | leased
      · exact .inr (lease.buffers.reads _ List.mem_cons_self i inside)
      · exact .inr (lease.buffers.readsRFC _ leased i inside)
  · intro area write i inside
    have permitted := bounded.2 area write
    rcases List.mem_append.mp permitted with stack | output
    · exact .inl (lease.stackWritable area stack i inside)
    · have eq := List.mem_singleton.mp output
      subst area
      exact .inr (lease.buffers.writeTimer i inside)


theorem timer_access_equal : TimerAccessExpected := by
  intro base s e member
  have before : Safe (frame s) (ptr s 0) (ptr s 1) (beforeCommit base s) := by
    unfold beforeCommit
    dsimp only
    simp only [safeAppend]
    refine ⟨⟨lossScanSafe base s, lossGateSafe _ _ _ _⟩, ?_⟩
    split
    · exact safeNil
    · apply safeAppend.mpr
      refine ⟨creditSafe _ _ _ _ _, ?_⟩
      split
      · exact safeNil
      · unfold publicProbePart
        dsimp only
        simp only [safeAppend]
        refine ⟨⟨⟨by simp [safeCons, safeNil, BoundedEvent],
          ⟨⟨probeSafe _ _ _ _ _ _ .initial, probeSafe _ _ _ _ _ _ .handshake⟩,
            probeSafe _ _ _ _ _ _ .application⟩⟩, by simp [safeCons, safeNil, BoundedEvent]⟩, ?_⟩
        split
        · exact antiSafe _ _ _ _ _
        · exact safeNil
  have bounded := (safeAppend.mpr ⟨before, tailSafe base s⟩) e member
  exact ⟨bounded, fun lease => leasedEvent lease e bounded⟩

end Quic.SetLossTimer.RFC9002.ARM64
