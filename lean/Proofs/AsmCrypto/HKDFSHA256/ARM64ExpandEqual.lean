import Proofs.AsmCrypto.HKDFSHA256.ARM64ExpandInitTrace
import Proofs.AsmCrypto.HKDFSHA256.ARM64ExpandBlockTrace

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress
  rangeEvents range_agree_on runRange decodeRange)

set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

private theorem same_exit_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (atA : (loopGuard a).pc = (loopGuard b).pc)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand 0xe8 2 a ++ rangeEvents expand 0x1e0 1 (loopGuard a) =
      rangeEvents expand 0xe8 2 b ++ rangeEvents expand 0x1e0 1 (loopGuard b) := by
  have branch := expand_loop_guard_trace pc sp atA liveA liveB
  have zero (s : Arm64.State) :
      runRange expand 0x1e0 1 s = some ((s.writeReg64 .x0 0#64).setPC (s.pc + 4#64)) := by
    have h : decodeRange expand 0x1e0 1 = some [.moveWide .W64 .MOVZ .x0 0#16 0] := by decide +kernel
    rw [runRange, h]
    rfl
  have status := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (zero (loopGuard a)) (zero (loopGuard b)) liveA liveB atA sp (by simp [RegistersAgree])).1
  rw [branch, status]

def expandBlockBound (info : Nat) := 116 + Crypto.HMACSHA256.ARM64.finishStepBound (97 + info)

def pairBound (prk info length : Nat) :=
  startBound prk info + hkdfBlockCount length * expandBlockBound info + 32

theorem ExpandInvocation.execution_agrees {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) :
    ∃ outA outB events, LinkedExecution base a.state events outA ∧ LinkedExecution base b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) ∧
      events.length ≤ pairBound a.prk.bytes.size a.info.bytes.size a.length := by
  let limit := hkdfBlockCount a.length
  let limitB := hkdfBlockCount b.length
  have publicArgs := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 192#64) same.2.1
  have link := same.2.2
  have sameStatus := ExpandInvocation.status_public same
  by_cases success : expandStatus a.buffers a.prk a.info a.length = 0
  · have successB := sameStatus.symm.trans success
    have roomA := expand_room_of_success success
    have roomB := expand_room_of_success successB
    have loops : limit = limitB := congrArg hkdfBlockCount publicArgs.length
    obtain ⟨firstA, firstB, firstObs, frontA, frontB, invA, invB, frontBound⟩ :=
      ExpandInvocation.success_seed_agree same success
    have run_loop (fuel index : Nat) (complete : index + fuel = limit)
        (headA headB : Arm64.State) (events : List InstructionObservation)
        (left : LinkedExecution base a.state events headA)
        (right : LinkedExecution base b.state events headB)
        (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
        (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index) :
        ∃ endA endB all, LinkedExecution base a.state all endA ∧ LinkedExecution base b.state all endB ∧
          LoopInvariant base a.buffers a.state endA a.prk a.info a.length limit ∧
          LoopInvariant base b.buffers b.state endB b.prk b.info b.length limitB ∧
          all.length ≤ events.length + fuel * expandBlockBound a.info.bytes.size := by
      induction fuel generalizing index headA headB events with
      | zero =>
        have sameIdx : index = limit := by omega
        exact ⟨headA, headB, events, left, right, sameIdx ▸ invA, (sameIdx.trans loops) ▸ invB,by simp⟩
      | succ fuel ih =>
        have moreA : index < limit := by omega
        have moreB : index < limitB := loops ▸ moreA
        obtain ⟨nextA, stepA, blockA, costA, nextInvA, ⟨traceA⟩⟩ := a.caller.expand_block roomA left invA moreA
        obtain ⟨nextB, stepB, blockB, _, nextInvB, ⟨traceB⟩⟩ := b.caller.expand_block roomB right invB moreB
        have trace := traceA.same_trace traceB publicArgs stack
        obtain ⟨stop,stopB,total,exec,execB,final,finalB,cost⟩ := ih (index + 1) (by omega) nextA nextB (events ++ stepA)
          (left.append blockA) (right.append (trace.symm ▸ blockB)) nextInvA nextInvB
        have bytes : (hkdfBlockInner a.prk a.info index a.buffers.scratch.bytes).bytes.size ≤
            97 + a.info.bytes.size := by rw [hkdfBlockInner_size];split <;> omega
        have stepBound : stepA.length ≤ expandBlockBound a.info.bytes.size :=
          Nat.le_trans costA (Nat.add_le_add_left (finish_bound _ _ bytes) _)
        refine ⟨stop,stopB,total,exec,execB,final,finalB,?_⟩
        rw [List.length_append] at cost
        rw [Nat.succ_mul]
        omega
    obtain ⟨endA, endB, events, bodyA, bodyB, finalA, finalB, loopBound⟩ :=
      run_loop limit 0 (Nat.zero_add _) firstA firstB firstObs frontA frontB invA invB
    obtain ⟨outA, postA, tailA, exitBound, resultA, afterA⟩ := leave_loop a.caller roomA bodyA finalA success
    obtain ⟨outB, postB, tailB, _, resultB, afterB⟩ := leave_loop b.caller roomB bodyB finalB successB
    have atA : (loopGuard endA).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limit, Nat.lt_irrefl, if_false] using finalA.guard_path roomA (Nat.le_refl _)
    have atB : (loopGuard endB).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limitB, Nat.lt_irrefl, if_false] using finalB.guard_path roomB (Nat.le_refl _)
    have after := same_exit_trace (finalA.pc.trans finalB.pc.symm)
      (finalA.sp.trans (stack.trans finalB.sp.symm)) (atA.trans atB.symm) finalA.live finalB.live
    have tails : postA = postB := by rw [afterA, afterB, after, stack, link]
    refine ⟨outA, outB, events ++ postA, bodyA.append tailA, bodyB.append (tails.symm ▸ tailB), resultA, resultB, ?_⟩
    rw [List.length_append]
    unfold pairBound
    unfold limit at loopBound
    omega
  · have failB : expandStatus b.buffers b.prk b.info b.length ≠ 0 := fun h => success (sameStatus.trans h)
    obtain ⟨outA, xs, runA, exitBound, resultA, obsA⟩ := a.caller.failure_execution success
    obtain ⟨outB, ys, runB, _, resultB, obsB⟩ := b.caller.failure_execution failB
    have trace : xs = ys := by rw [obsA, obsB, ExpandInvocation.preflight_public same, stack, link]
    refine ⟨outA, outB, xs, runA, trace.symm ▸ runB, resultA, resultB, ?_⟩
    unfold pairBound startBound
    omega

end Crypto.HKDFSHA256.ARM64
