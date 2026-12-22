import Proofs.AsmCrypto.HKDFSHA256.X86ExpandConcurrency
import Proofs.AsmCrypto.HKDFSHA256.X86ExpandBlockTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (LinkedExecution routineAddress
  key_native_events_equal KeyPublic rangeEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 6600000

theorem ExpandInvocation.status_public {base : Val} {a b : ExpandInvocation base} (same : a.Public b) :
    expandStatus a.buffers a.prk a.info a.length = expandStatus b.buffers b.prk b.info b.length := by
  have p := same.1
  simp only [expandStatus, hkdfExpand, hkdfExpandScratchRequired, p.length, p.scratchCapacity, p.outputCapacity, p.infoCount]
  by_cases long : hkdfMaxLength < b.length
  · simp only [if_pos long, HkdfExpandResult.status]
  · by_cases small : b.buffers.scratch.bytes < 129 + b.info.bytes.size ∨
        b.buffers.output.bytes < hkdfExpandOutputRequired b.length
    · simp only [if_neg long, if_pos small, HkdfExpandResult.status]
    · simp only [if_neg long, if_neg small, HkdfExpandResult.status]

theorem ExpandInvocation.preflight_public {base : Val} {a b : ExpandInvocation base} (same : a.Public b) :
    preflightEvents base a.buffers (a.state.regs.get .rsp) a.info.bytes.size a.length =
      preflightEvents base b.buffers (b.state.regs.get .rsp) b.info.bytes.size b.length := by
  have p := same.1
  simp only [preflightEvents, lengthTrace, scratchTrace, spaceTrace, capacityTrace, p.length, p.scratchCapacity,
    p.outputCapacity, p.lengthAddress, p.infoAddress, p.scratchAddress, p.outputAddress, p.infoCount, same.2.1] <;> rfl

def startBound (prk info : Nat) : Nat :=
  128 + Crypto.HMACSHA256.X86_64.keyStepBound prk + 16 * info

theorem ExpandInvocation.success_seed_agree {base : Val} {a b : ExpandInvocation base} (same : a.Public b)
    (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ headA headB events, LinkedExecution base a.authority a.state events headA ∧
      LinkedExecution base b.authority b.state events headB ∧
      LoopInvariant base a.buffers a.state headA a.prk a.info a.length 0 ∧
      LoopInvariant base b.buffers b.state headB b.prk b.info b.length 0 ∧
      events.length ≤ startBound a.prk.bytes.size a.info.bytes.size := by
  have p := same.1
  have ok := (ExpandInvocation.status_public same).symm.trans success
  have roomA := expand_room_of_status success
  have roomB := expand_room_of_status ok
  have stack : localStack a.state = localStack b.state := congrArg (· - 152#64) same.2.1
  obtain ⟨checkA, firstA, frontA, firstCount, preA, shapeA⟩ := a.caller.preflight_with_events
  obtain ⟨checkB, firstB, frontB, _, preB, shapeB⟩ := b.caller.preflight_with_events
  have start := shapeA.trans ((ExpandInvocation.preflight_public same).trans shapeB.symm)
  have pathA := preA.next
  have pathB := preB.next
  rw [success] at pathA
  rw [ok] at pathB
  have argsA := make_key_arguments (base := base) pathA.2.1 preA.sp preA.live preA.direction
  have argsB := make_key_arguments (base := base) pathB.2.1 preB.sp preB.live preB.direction
  have keyPublic : KeyPublic (expandKeyState base checkA) (expandKeyState base checkB) a.prk b.prk :=
    ⟨by rw [argsA.sp, argsB.sp, stack], by rw [argsA.input, argsB.input, p.prkAddress],
      by rw [argsA.output, argsB.output, stack], p.prkOffset, p.prkCount⟩
  obtain ⟨keyA, keyObsA, keyRunA, keyShapeA, keyResultA⟩ := a.caller.normalize_key frontA preA success
  obtain ⟨keyB, keyObsB, keyRunB, keyShapeB, keyResultB⟩ := b.caller.normalize_key frontB preB ok
  have keys : keyObsA = keyObsB := by
    rw [keyShapeA, keyShapeB, key_call_events _ preA.live, key_call_events _ preB.live, pathA.1, pathB.1,
      preA.sp, preB.sp, stack, key_native_events_equal keyPublic]
  let throughKeyA := frontA.append keyRunA
  let throughKeyB := frontB.append keyRunB
  obtain ⟨copyA, copyObsA, copyRunA, copyShapeA, copyResultA⟩ :=
    a.caller.copy_info roomA.scratch throughKeyA keyResultA
  obtain ⟨copyB, copyObsB, copyRunB, copyShapeB, copyResultB⟩ :=
    b.caller.copy_info roomB.scratch throughKeyB keyResultB
  have copies : copyObsA = copyObsB := by
    rw [copyShapeA, copyShapeB, info_events _ keyResultA.live, info_events _ keyResultB.live,
      keyResultA.pc, keyResultB.pc, keyResultA.infoPtr, keyResultB.infoPtr,
      p.infoAddress, p.scratchAddress, p.infoOffset, p.infoCount]
  let throughCopyA := throughKeyA.append copyRunA
  let throughCopyB := throughKeyB.append copyRunB
  obtain ⟨headA, seedA, initA, readyA, seedShapeA⟩ := a.caller.seed_loop roomA throughCopyA copyResultA
  obtain ⟨headB, seedB, initB, readyB, seedShapeB⟩ := b.caller.seed_loop roomB throughCopyB copyResultB
  have counters : rangeEvents seedCounterCode (seedHeaderState copyA) = rangeEvents seedCounterCode (seedHeaderState copyB) := by
    have pc : (seedHeaderState copyA).rip = (seedHeaderState copyB).rip := congrArg (· + 25#64) (copyResultA.pc.trans copyResultB.pc.symm)
    have sp : (seedHeaderState copyA).regs.get .rsp = (seedHeaderState copyB).regs.get .rsp := by
      simpa (config := {decide := true}) only [seedHeaderState, Regs.get_set_ne] using copyResultA.sp.trans (stack.trans copyResultB.sp.symm)
    rw [seed_counter_events (seedHeaderState copyA) copyResultA.live, seed_counter_events (seedHeaderState copyB) copyResultB.live, pc, sp]
  have seeds : seedA = seedB := by
    rw [seedShapeA, seedShapeB, seed_header_events _ copyResultA.live, seed_header_events _ copyResultB.live,
      copyResultA.pc, copyResultB.pc, copyResultA.output, copyResultB.output, copyResultA.scratch,
      copyResultB.scratch, p.outputAddress, p.scratchAddress, counters]
  have all : ((firstA ++ keyObsA) ++ copyObsA) ++ seedA = ((firstB ++ keyObsB) ++ copyObsB) ++ seedB := by
    rw [start, keys, copies, seeds]
  refine ⟨headA, headB, _, throughCopyA.append initA, all.symm ▸ throughCopyB.append initB, readyA, readyB, ?_⟩
  change (((firstA ++ keyObsA) ++ copyObsA) ++ seedA).length ≤ _
  have keyBound := Crypto.HMACSHA256.X86_64.key_native_step_bound base (expandKeyState base checkA) a.prk
  simp only [startBound,keyShapeA,copyShapeA,seedShapeA,List.length_append,rangeEvents_count,
    Crypto.HMACSHA256.X86_64.copyEvents,List.length_map,List.length_range]
  change firstA.length + (2 + _) + (4 + _) + (5 + 2) ≤ _
  omega

private theorem exit_agree {a b : Cpu} (liveA : a.ms = none) (liveB : b.ms = none)
    (pc : a.rip = b.rip) (sp : a.regs.get .rsp = b.regs.get .rsp)
    (zeroPC : (loopState a).rip = (loopState b).rip) :
    rangeEvents loopCode a ++ rangeEvents successCode (loopState a) =
      rangeEvents loopCode b ++ rangeEvents successCode (loopState b) := by
  rw [loop_events a liveA, loop_events b liveB, pc, sp]
  change _ ++ [((loopState a).rip, successCode[0]!, [])] = _ ++ [((loopState b).rip, successCode[0]!, [])]
  rw [zeroPC]

def pairBound (prk info length : Nat) :=
  startBound prk info + hkdfBlockCount length * expandBlockBound info + 32

theorem ExpandInvocation.executions_agree {base : Val} {a b : ExpandInvocation base} (same : a.Public b) :
    ∃ outA outB events, LinkedExecution base a.authority a.state events outA ∧
      LinkedExecution base b.authority b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) ∧
      events.length ≤ pairBound a.prk.bytes.size a.info.bytes.size a.length := by
  let limit := hkdfBlockCount a.length
  let limitB := hkdfBlockCount b.length
  have p := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 152#64) same.2.1
  have status := ExpandInvocation.status_public same
  by_cases success : expandStatus a.buffers a.prk a.info a.length = 0
  · have ok := status.symm.trans success
    have roomA := expand_room_of_status success
    have roomB := expand_room_of_status ok
    have limits : limit = limitB := congrArg hkdfBlockCount p.length
    obtain ⟨startA, startB, front, runA, runB, initA, initB, frontBound⟩ := ExpandInvocation.success_seed_agree same success
    have loops (fuel index : Nat) (done : index + fuel = limit) (headA headB : Cpu) (events : List Event)
        (left : LinkedExecution base a.authority a.state events headA)
        (right : LinkedExecution base b.authority b.state events headB)
        (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
        (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index) :
        ∃ stopA stopB trace, LinkedExecution base a.authority a.state trace stopA ∧
          LinkedExecution base b.authority b.state trace stopB ∧
          LoopInvariant base a.buffers a.state stopA a.prk a.info a.length limit ∧
          LoopInvariant base b.buffers b.state stopB b.prk b.info b.length limitB ∧
          trace.length ≤ events.length + fuel * expandBlockBound a.info.bytes.size := by
      induction fuel generalizing index headA headB events with
      | zero =>
        have last : index = limit := by omega
        exact ⟨headA, headB, events, left, right, last ▸ invA, (last.trans limits) ▸ invB,by simp⟩
      | succ fuel ih =>
        have anotherA : index < limit := by omega
        have anotherB : index < limitB := limits ▸ anotherA
        obtain ⟨nextA, xs, stepA, costA, nextInvA, ⟨tA⟩⟩ := a.caller.expand_block roomA left invA anotherA
        obtain ⟨nextB, ys, stepB, _, nextInvB, ⟨tB⟩⟩ := b.caller.expand_block roomB right invB anotherB
        have steps := tA.same_trace tB invA invB p stack
        obtain ⟨stop,stopB,total,exec,execB,final,finalB,cost⟩ := ih (index + 1) (by omega) nextA nextB (events ++ xs)
          (left.append stepA) (right.append (steps.symm ▸ stepB)) nextInvA nextInvB
        refine ⟨stop,stopB,total,exec,execB,final,finalB,?_⟩
        rw [List.length_append] at cost
        rw [Nat.succ_mul]
        omega
    obtain ⟨stopA, stopB, trace, bodyA, bodyB, invA, invB, loopBound⟩ :=
      loops limit 0 (Nat.zero_add _) startA startB front runA runB initA initB
    obtain ⟨outA, tailA, backA, exitBound, resultA, shapeA⟩ := a.caller.leave_loop roomA bodyA invA success
    obtain ⟨outB, tailB, backB, _, resultB, shapeB⟩ := b.caller.leave_loop roomB bodyB invB ok
    have pcA : (loopState stopA).rip = routineAddress base expand + 0x1cb#64 := by
      simpa only [limit, Nat.lt_irrefl, if_false] using invA.guard_path roomA (Nat.le_refl limit)
    have pcB : (loopState stopB).rip = routineAddress base expand + 0x1cb#64 := by
      simpa only [limitB, Nat.lt_irrefl, if_false] using invB.guard_path roomB (Nat.le_refl limitB)
    have exits := exit_agree invA.live invB.live (invA.pc.trans invB.pc.symm)
      (invA.sp.trans (stack.trans invB.sp.symm)) (pcA.trans pcB.symm)
    have tails : tailA = tailB := by rw [shapeA, shapeB, exits, stack]
    refine ⟨outA, outB, trace ++ tailA, bodyA.append backA, bodyB.append (tails.symm ▸ backB), resultA, resultB, ?_⟩
    rw [List.length_append]
    unfold pairBound
    unfold limit at loopBound
    omega
  · have no : expandStatus b.buffers b.prk b.info b.length ≠ 0 := fun h => success (status.trans h)
    obtain ⟨outA, xs, runA, exitBound, resultA, shapeA⟩ := a.caller.failure_with_events success
    obtain ⟨outB, ys, runB, _, resultB, shapeB⟩ := b.caller.failure_with_events no
    have tail : xs = ys := by rw [shapeA, shapeB, ExpandInvocation.preflight_public same, stack]
    refine ⟨outA, outB, xs, runA, tail.symm ▸ runB, resultA, resultB, ?_⟩
    unfold pairBound startBound
    omega

end Crypto.HKDFSHA256.X86_64
