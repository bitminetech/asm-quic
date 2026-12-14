import Expected.QuicSetLossTimerRFCARM64ProbeSchedule
import Proofs.QuicSetLossTimerRFCARM64LossIteration
import Proofs.QuicSetLossTimerRFCARM64Eligibility
import Proofs.QuicSetLossTimerRFCARM64ProbeCall
import Proofs.QuicSetLossTimerRFCARM64ProbeUpdate

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage subApart separateOffset word_roundtrip write64_canRead
  write64_canWrite write64_readOutside)

set_option maxRecDepth 6000
set_option maxHeartbeats 9000000

private theorem stackSlot {conn sp : Word} (sep : apart conn connectionSize sp 80)
    (j : Nat) (fits : j+8 ≤ 80) :
    apart conn connectionSize (sp + BitVec.ofNat 64 j) 8 := by
  simpa only [BitVec.add_zero] using subApart sep (i := 0) (j := j) (m := connectionSize) (n := 8)
    (by omega) fits

private theorem fieldSlot {conn sp : Word} (sep : apart conn connectionSize sp 80)
    (i j : Nat) (inside : i+8 ≤ connectionSize) (fits : j+8 ≤ 80) :
    apart (conn + BitVec.ofNat 64 i) 8 (sp + BitVec.ofNat 64 j) 8 :=
  subApart sep (i := i) (j := j) (m := 8) (n := 8) inside fits

private theorem spaceField (idx : Word) (h : idx.toNat < 3) (off : Word)
    (offset : off = spaceFlightOffset ∨ off = spaceSentOffset) :
    (Quic.Space.Registered.result idx + off).toNat + 8 ≤ connectionSize := by
  have possible : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 := by omega
  rcases possible with a | a | a
  all_goals
    have width : BitVec.ofNat 64 idx.toNat = idx := by simp
    have eq := width.symm.trans (congrArg (BitVec.ofNat 64) a)
    rw [eq]
    rcases offset with rfl | rfl <;> decide +kernel

private theorem permissionAfter (s : State) (addr : Word) (h : s.mem.canRead addr 8 = true) :
    (lookupMemory s).canRead addr 8 = true := by
  unfold lookupMemory
  exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ h)

private theorem fieldAfter (s : State) (sep : apart (ptr s 19) connectionSize s.sp 80)
    (off : Word) (inside : off.toNat + 8 ≤ connectionSize) :
    (lookupMemory s).read64 (ptr s 19 + off) = s.mem.read64 (ptr s 19 + off) := by
  have separation (j : Nat) (fits : j+8 ≤ 80) : apart (ptr s 19 + off) 8 (s.sp + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.ofNat_toNat] using fieldSlot sep off.toNat j inside fits
  unfold lookupMemory
  exact (write64_readOutside _ _ _ _ (separation 56 (by decide))).trans
    (write64_readOutside _ _ _ _ (separation 48 (by decide)))

private theorem imageAfter {s : State} {base : Word} {ws : List (BitVec 32)}
    (code : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      s.mem.canExec a 4 = true ∧ s.mem.read32 a = ws[i.val])
    (ins : apart base (4 * ws.length) (s.sp+48) 8)
    (out : apart base (4 * ws.length) (s.sp+56) 8) :
    ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      (lookupMemory s).canExec a 4 = true ∧ (lookupMemory s).read32 a = ws[i.val] := by
  unfold lookupMemory
  exact stableImage (stableImage code ins) out

private theorem alignmentFlag (s : State) (aligned : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have mask : s.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact aligned
  simp [State.spAligned, mask]

private theorem eligibilityBound (base : Word) (s : State) : (eligibilityTrace base s).length ≤ 12 := by
  unfold eligibilityTrace
  split
  · simp
  · split <;> split <;> simp

private theorem returnBound (path : ProbeCall) (base : Word) (s : State) :
    (periodReturnTrace path base s).length ≤ 3 := by
  unfold periodReturnTrace
  split <;> simp

private theorem deadlineBound (path : ProbeCall) (base origin period : Word) :
    (computedDeadlineTrace path base origin period).length ≤ 5 := by
  unfold computedDeadlineTrace
  dsimp only
  split <;> split <;> simp

theorem public_period_trace (base : Word) (s : State) :
    Quic.PTOPeriodUncapped.ARM64.fullTrace base s =
      publicFullTrace base (ptr s 0) (ptr s 1) (ptr s 2) (Quic.PTOPeriodUncapped.ARM64.inputs s) := rfl

theorem probe_iteration_schedule_equal : ProbeIterationScheduleExpected := by
  intro base s entry
  obtain ⟨start, ret, call, leaf, pc, running, stack, mem, _, conn, index, min, _, indexAddress, outAddress⟩ :=
    lookup_pointers_equal .probe base s entry.toLookupEntry
  have small : (ptr s 20).toNat < 3 := entry.validIndex
  have timer : HasImage base (lookupMemory s) :=
    imageAfter entry.timerImage entry.indexTimerCode entry.outputTimerCode
  have period : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) (lookupMemory s) :=
    imageAfter entry.periodImage entry.indexPeriodCode entry.outputPeriodCode
  have retAlign : ret.spAligned = true := by
    apply alignmentFlag
    rw [stack]
    exact entry.stackAligned
  have packetSpace : probeSpaceAddress ret = probeSpace s := by
    unfold probeSpaceAddress probeSpace
    rw [conn, stack, mem]
    unfold lookupMemory
    rw [word_roundtrip]
  have flightAddr : probeFlightAddress ret = probeSpace s + spaceFlightOffset := by
    unfold probeFlightAddress
    rw [packetSpace]
    rfl
  have flagsAddr : probeFlagsAddress ret = ptr s 19 + flagsOffset := by
    unfold probeFlagsAddress
    rw [conn]
    rfl
  obtain ⟨u, tests, dest, alive, uMem, uStack, packet, keep, launch⟩ :=
    eligibility_equal base ret (mem ▸ timer) running pc retAlign
      (by rw [stack, mem]; exact permissionAfter s _ entry.outputReadable)
      (by rw [flightAddr, mem]; exact permissionAfter s _ entry.flightReadable)
      (by intro _ _; rw [flagsAddr, mem]; exact permissionAfter s _ entry.flagsReadable)
  have flight := fieldAfter s entry.connStack
    (Quic.Space.Registered.result (ptr s 20) + spaceFlightOffset)
      (spaceField (ptr s 20) small _ (Or.inl rfl))
  have flightValue : ret.mem.read64 (probeFlightAddress ret) =
      s.mem.read64 (probeSpace s + spaceFlightOffset) := by
    simpa only [flightAddr, mem, probeSpace, BitVec.add_assoc] using flight
  have flagsValue : ret.mem.read64 (probeFlagsAddress ret) = s.mem.read64 (ptr s 19 + flagsOffset) := by
    rw [flagsAddr, mem]
    exact fieldAfter s entry.connStack flagsOffset (by decide)
  have eligible : probeEligible ret ↔ probeCanRun s := by
    unfold probeEligible probeCanRun
    rw [flightValue, flagsValue, index]
  have uMem' := uMem.trans mem
  have uStack' := uStack.trans stack
  have uConn : ptr u 19 = ptr s 19 := (keep 19 (by decide) (by decide) (by decide) (by decide)).trans conn
  have uIndex : ptr u 20 = ptr s 20 := (keep 20 (by decide) (by decide) (by decide) (by decide)).trans index
  have uMin : ptr u 21 = ptr s 21 := (keep 21 (by decide) (by decide) (by decide) (by decide)).trans min
  have bound := eligibilityBound base ret
  let trace := lookupTrace .probe base s ++ (spaceTrace (spaceBase base) start).map asEvent ++
    eligibilityTrace base ret
  have tested : LinkedFetched base s trace u := by
    have h := LinkedFetched.timer call (LinkedFetched.space leaf (LinkedFetched.timer tests (.done u)))
    simpa only [List.append_assoc, List.append_nil, trace] using h
  have eligibilityEvents : eligibilityTrace base ret =
      publicEligibility base s.sp (ptr s 19) (probeSpace s)
        (s.mem.read64 (probeSpace s + spaceFlightOffset)) (ptr s 20)
        (s.mem.read64 (ptr s 19 + flagsOffset)) := by
    have choice : probeEligible ret = probeCanRun s := propext eligible
    unfold eligibilityTrace publicEligibility
    rw [flightValue, flightAddr, flagsAddr, stack, index]
    simp only [choice, probeCanRun]
  have traceEq : trace = publicLookup .probe base s.sp ++ stackSpaceTrace base s.sp ++
      publicEligibility base s.sp (ptr s 19) (probeSpace s)
        (s.mem.read64 (probeSpace s + spaceFlightOffset)) (ptr s 20)
        (s.mem.read64 (ptr s 19 + flagsOffset)) := by
    unfold trace
    rw [show (spaceTrace (spaceBase base) start).map asEvent = stackSpaceTrace base s.sp from
      stack_space_trace base s.sp start indexAddress outAddress, eligibilityEvents]
    rfl
  have traceBound : trace.length ≤ 24 := by
    have pre : (lookupTrace .probe base s).length = 5 := rfl
    have next : ((spaceTrace (spaceBase base) start).map asEvent).length = 7 := rfl
    simp only [trace, List.length_append, pre, next]
    omega
  have codeU : HasImage base u.mem := uMem' ▸ timer
  by_cases chooseProbe : probeCanRun s
  · have ready := eligible.mpr chooseProbe
    obtain ⟨connArg, indexArg⟩ := launch ready
    have connArg' : ptr u 0 = ptr s 19 := connArg.trans conn
    have indexArg' : ptr u 1 = ptr s 20 := indexArg.trans index
    have startPC : u.pc = addr base 58 := by simpa only [ready, if_true] using dest
    have codePeriod : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) u.mem := uMem' ▸ period
    have w (p : Word) (h : s.mem.canWrite p 8 = true) : u.mem.canWrite p 8 = true := by
      rw [uMem']
      unfold lookupMemory
      rw [write64_canWrite, write64_canWrite]
      exact h
    have r (p : Word) (h : s.mem.canRead p 8 = true) : u.mem.canRead p 8 = true := by
      rw [uMem']
      exact permissionAfter s p h
    have input (off : Word) (h : off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset]) :
        u.mem.canRead (ptr u 0 + off) 8 = true := by
      rw [connArg']
      exact r _ (entry.inputWordsReadable off h)
    have origin : originAddress .inFlight u = probeSpace s + spaceSentOffset := by
      change ptr u 22 + 64 = _
      rw [packet, packetSpace]
      rfl
    have resume : (addr base (ProbeCall.resume .inFlight)).toNat % 4 = 0 :=
      (codeU ⟨62, by decide⟩).1
    have startEntry : PeriodCallEntry .inFlight base u := by
      refine ⟨codeU, codePeriod, startPC, alive, ?_, resume, connArg' ▸ entry.connExtent,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [uStack']; exact entry.stackAligned
      · rw [uStack']; exact entry.inputExtent
      · rw [uStack']; exact entry.outputExtent
      · rw [connArg', uStack']; exact stackSlot entry.connStack 48 (by decide)
      · rw [connArg', uStack']; exact stackSlot entry.connStack 56 (by decide)
      · exact separateOffset u.sp (i := 48) (m := 8) (j := 56) (n := 8) (by decide) (by decide)
      · rw [uStack']; exact entry.indexTimerCode
      · rw [uStack']; exact entry.indexPeriodCode
      · rw [uStack']; exact entry.outputPeriodCode
      · rw [uStack']; exact w _ entry.indexWritable
      · rw [uStack']; exact w _ entry.outputWritable
      · rw [uStack']; exact r _ entry.indexReadable
      · exact input varianceOffset (by simp)
      · exact input smoothOffset (by simp)
      · exact input delayOffset (by simp)
      · exact input countOffset (by simp)
    have originSep (j : Nat) (fits : j+8 ≤ 80) :
        apart (originAddress .inFlight u) 8 (s.sp + BitVec.ofNat 64 j) 8 := by
      rw [origin]
      let off := Quic.Space.Registered.result (ptr s 20) + spaceSentOffset
      have lim : off.toNat+8 ≤ connectionSize := spaceField (ptr s 20) small _ (Or.inr rfl)
      simpa only [probeSpace, BitVec.add_assoc, BitVec.ofNat_toNat, off] using
        fieldSlot entry.connStack off.toNat j lim fits
    have probeEntry : ProbeCallEntry .inFlight base u := by
      refine ⟨startEntry, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [uStack']; exact entry.outputTimerCode
      · rw [uStack']; exact r _ entry.outputReadable
      · intro eq
        cases eq
      · rw [origin]; exact r _ entry.sentReadable
      · rw [uStack']; exact originSep 48 (by decide)
      · rw [uStack']; exact originSep 56 (by decide)
    obtain ⟨ptoStart, ptoRet, due, timerCall, arguments, ptoLeaf, after, duePC, dueRunning, dueStack,
      dueMem, deadlineWord, maintained, ptoLength, ptoConn, ptoInput, ptoOutput, ptoStack, ptoStatus, ptoOrigin⟩ :=
      probe_access_equal .inFlight base u probeEntry
    have wordInputs : periodInputs u = probeWord s := by
      unfold periodInputs probeWord
      rw [connArg', indexArg', uMem']
      rw [fieldAfter s entry.connStack smoothOffset (by decide),
        fieldAfter s entry.connStack varianceOffset (by decide),
        fieldAfter s entry.connStack delayOffset (by decide),
        fieldAfter s entry.connStack countOffset (by decide)]
    have memoryEq : due.mem = probeIterationMemory s := by
      rw [dueMem, probeIterationMemory, if_pos chooseProbe, periodCallMemory, wordInputs, uMem', uStack', indexArg']
      rfl
    have dueCode : HasImage base due.mem := by
      rw [dueMem]
      unfold periodCallMemory
      let m := u.mem.write64 (u.sp + 48) (ptr u 1)
      have code : HasImage base m := stableImage codeU startEntry.inputTimerCode
      split
      · exact code
      · exact stableImage code probeEntry.timerOutputCode
    have dueIndex : ptr due 20 = ptr s 20 := (maintained 20 (by decide) (by decide)).trans uIndex
    obtain ⟨t, update, endPC, endMem, endStatus, endSP, endMin, endIndex, endRegs⟩ :=
      probe_update_equal base due dueCode dueRunning duePC (dueIndex ▸ small)
    rw [dueIndex] at endPC endIndex
    have originValue : u.mem.read64 (originAddress .inFlight u) =
        s.mem.read64 (probeSpace s + spaceSentOffset) := by
      rw [origin, uMem']
      simpa only [probeSpace, BitVec.add_assoc] using
        fieldAfter s entry.connStack (Quic.Space.Registered.result (ptr s 20) + spaceSentOffset)
          (spaceField (ptr s 20) small _ (Or.inr rfl))
    have periodValue : probePeriod u = (Quic.PTOPeriodUncapped.result (probeWord s)).2.getD unset := by
      unfold probePeriod
      rw [wordInputs]
    rw [deadlineWord, originValue, periodValue, maintained 21 (by decide) (by decide), uMin] at endMin
    let continuation := periodReturnTrace .inFlight base ptoRet ++ originTrace .inFlight base ptoRet ++
      computedDeadlineTrace .inFlight base (u.mem.read64 (originAddress .inFlight u)) (probePeriod u)
    let tail := periodCallTrace .inFlight base u ++
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) ptoStart).map asEvent ++
      continuation ++ ([72,73,74,75,76].map fun n => (addr base n, [], []))
    have ran : LinkedFetched base u tail t := by
      have events := LinkedFetched.timer timerCall (LinkedFetched.period ptoLeaf
        (LinkedFetched.timer after (LinkedFetched.timer update (.done t))))
      simpa only [List.append_nil, List.append_assoc, tail, continuation] using events
    have length : tail.length ≤ 47 := by
      have callLen : (periodCallTrace .inFlight base u).length = 4 := rfl
      have listLen : ([72,73,74,75,76].map fun n => (addr base n, [], []) : List Event).length = 5 := rfl
      have clockLen : (originTrace .inFlight base ptoRet).length = 1 := rfl
      have a := returnBound .inFlight base ptoRet
      have b := deadlineBound .inFlight base (u.mem.read64 (originAddress .inFlight u)) (probePeriod u)
      simp only [tail, continuation, List.length_append, List.length_map, callLen, clockLen]
      change 4 + (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) ptoStart).length +
        ((periodReturnTrace .inFlight base ptoRet).length + 1 +
         (computedDeadlineTrace .inFlight base (u.mem.read64 (originAddress .inFlight u))
            (probePeriod u)).length) + 5 ≤ 47
      omega
    have periodEvents : periodReturnTrace .inFlight base ptoRet =
        publicPeriodReturn .inFlight base s.sp (Quic.PTOPeriodUncapped.result (probeWord s)).1 := by
      simp only [periodReturnTrace, publicPeriodReturn, ptoStack, ptoStatus, uStack', wordInputs]
    have originEvents : originTrace .inFlight base ptoRet =
        publicOrigin .inFlight base s.sp (probeSpace s + spaceSentOffset) := by
      simp only [originTrace, publicOrigin, ptoOrigin, origin]
    have leafEvents : Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) ptoStart =
        publicFullTrace (ptoBase base) (ptr s 19) (s.sp + 48) (s.sp + 56) (probeWord s) := by
      rw [public_period_trace, ptoConn, ptoInput, ptoOutput, uStack', connArg', arguments, wordInputs]
    have allEvents : trace ++ tail = publicProbeIteration base s := by
      have callEvents : periodCallTrace .inFlight base u = publicPeriodCall .inFlight base s.sp := by
        simp only [periodCallTrace, publicPeriodCall, uStack']
      simp only [traceEq, tail, continuation, callEvents, leafEvents, periodEvents, originEvents,
        originValue, periodValue, publicProbeIteration, if_pos chooseProbe, publicProbeCompute,
        List.append_assoc]
    refine ⟨t, allEvents ▸ tested.append ran, ?_, endPC, endStatus,
      endSP.trans (dueStack.trans uStack'), ?_, endIndex, ?_, endMem.trans memoryEq, ?_⟩
    · rw [← allEvents, List.length_append]
      omega
    · exact (endRegs 19 (by decide) (by decide)).trans ((maintained 19 (by decide) (by decide)).trans uConn)
    · rw [probeIterationCandidate, if_pos chooseProbe]
      exact endMin
    · exact (endRegs 22 (by decide) (by decide)).trans
        ((maintained 22 (by decide) (by decide)).trans (packet.trans packetSpace))
  · have reject : ¬probeEligible ret := fun h => chooseProbe (eligible.mp h)
    have skipPC : u.pc = addr base 74 := by simpa only [reject, if_false] using dest
    obtain ⟨t, next, endPC, endMem, endStatus, endSP, endIndex, keepRegs⟩ :=
      probe_next_equal base u codeU alive skipPC (uIndex ▸ small)
    rw [uIndex] at endPC endIndex
    let tail : List Event := [74,75,76].map fun n => (addr base n, [], [])
    have ran : LinkedFetched base u tail t := by
      simpa only [List.append_nil] using LinkedFetched.timer next (.done t)
    have allEvents : trace ++ tail = publicProbeIteration base s := by
      simp only [traceEq, tail, publicProbeIteration, if_neg chooseProbe]
    refine ⟨t, allEvents ▸ tested.append ran, ?_, endPC, endStatus, endSP.trans uStack',
      (keepRegs 19 (by decide)).trans uConn, endIndex, ?_, ?_, ?_⟩
    · have len : tail.length = 3 := rfl
      rw [← allEvents, List.length_append, len]
      omega
    · rw [probeIterationCandidate, if_neg chooseProbe, keepRegs 21 (by decide), uMin]
    · rw [probeIterationMemory, if_neg chooseProbe]
      exact endMem.trans uMem'
    · exact (keepRegs 22 (by decide)).trans (packet.trans packetSpace)

theorem probe_iteration_equal : ProbeIterationExpected := by
  intro base s entry
  obtain ⟨t, run, rest⟩ := probe_iteration_schedule_equal base s entry
  exact ⟨_, t, run, rest⟩

end Quic.SetLossTimer.RFC9002.ARM64
