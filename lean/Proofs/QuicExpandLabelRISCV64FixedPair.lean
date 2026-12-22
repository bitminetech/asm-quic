import Proofs.QuicExpandLabelRISCV64FixedFront
import Proofs.QuicExpandLabelRISCV64FixedBlock

namespace Quic.ExpandLabel.RISCV64.ABI
open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers ExpandRoom expand_room_of_status)
open Quic.HkdfExtract.RISCV64.ABI

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {base : Addr} {s t u : CPU} {xs : List (List Access)} {r : Reg}
variable {b : ExpandBuffers} {prk msg : ByteList} {n j : Nat}

/-- The two platform registers are outside the HKDF callee-save set.
Carry the decoded write check through the paired expansion trace. -/
def Guarded (base : Addr) (xs : List (List Access)) : Prop :=
  ∀ r : Reg, r = 3#5 ∨ r = 4#5 → Good base r xs

private theorem key_public {base : Addr} {one two : CPU} {a b : ExpandBuffers} {n m : Nat}
    (left : Parameters a one n) (right : Parameters b two m) (source : a.prk.base = b.prk.base)
    (sp : one.reg 2#5 = two.reg 2#5) :
    (expandKeyState base one).reg 10#5 = (expandKeyState base two).reg 10#5 ∧
      (expandKeyState base one).reg 11#5 = (expandKeyState base two).reg 11#5 ∧
      (expandKeyState base one).reg 2#5 = (expandKeyState base two).reg 2#5 := by
  have input := left.prk.trans (source.trans right.prk.symm)
  have stack : one.reg 2 = two.reg 2 := sp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [expandKeyState, setPC_reg, reg_put, if_true, if_false, input, sp, stack]


theorem seedPair {base : Addr} {a b : ExpandInvocation base} (same : a.Public b)
    (keyLen : a.prk.bytes.size = 32)
    (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ headA headB events, ProgramExecution base a.state events headA ∧ ProgramExecution base b.state events headB ∧
      LoopInvariant base a.buffers a.state headA a.prk a.info a.length 0 ∧
      LoopInvariant base b.buffers b.state headB b.prk b.info b.length 0 ∧
      Guarded base events ∧ events.length ≤ startBound a.prk.bytes.size a.info.bytes.size := by
  have p := same.1
  have ok := (ExpandInvocation.status_public same).symm.trans success
  have roomA := expand_room_of_status success
  have roomB := expand_room_of_status ok
  have stack : localStack a.state = localStack b.state := congrArg (· - 208#64) same.2.1
  obtain ⟨checkA, firstA, frontA, firstCount, preA, shapeA⟩ := a.caller.preflight_with_events
  obtain ⟨checkB, firstB, frontB, _, preB, shapeB⟩ := b.caller.preflight_with_events
  have start := shapeA.trans ((ExpandInvocation.preflight_public same).trans shapeB.symm)
  have pathA := preA.next
  have pathB := preB.next
  rw [success] at pathA
  rw [ok] at pathB
  have checkSP := preA.sp.trans (stack.trans preB.sp.symm)
  obtain ⟨input, output, sp⟩ := key_public pathA.2.1 pathB.2.1 p.prkAddress checkSP
  obtain ⟨keyA, keyEventsA, x, keyRunA, keyCount, keyShapeA, keyTraceA, keyResultA⟩ := a.caller.normalize_key frontA preA success
  obtain ⟨keyB, keyEventsB, y, keyRunB, _, keyShapeB, keyTraceB, keyResultB⟩ := b.caller.normalize_key frontB preB ok
  have helper := key_same_trace keyTraceA keyTraceB rfl sp input output p.prkOffset p.prkCount
  have keys : keyEventsA = keyEventsB := by
    rw [keyShapeA, keyShapeB, key_args_agree (pathA.1.trans pathB.1.symm), helper]
  let throughKeyA := frontA.append keyRunA
  let throughKeyB := frontB.append keyRunB
  obtain ⟨copyA, copyEventsA, copyRunA, copyShapeA, copyCount, copyResultA⟩ :=
    a.caller.copy_info roomA.scratch throughKeyA keyResultA
  obtain ⟨copyB, copyEventsB, copyRunB, copyShapeB, _, copyResultB⟩ :=
    b.caller.copy_info roomB.scratch throughKeyB keyResultB
  have infoPtr := keyResultA.infoPtr.trans (p.infoAddress.trans keyResultB.infoPtr.symm)
  have copies : copyEventsA = copyEventsB := by
    rw [copyShapeA, copyShapeB, info_args_agree (keyResultA.pc.trans keyResultB.pc.symm) infoPtr,
      p.infoAddress, p.scratchAddress, p.infoOffset, p.infoCount]
  let throughCopyA := throughKeyA.append copyRunA
  let throughCopyB := throughKeyB.append copyRunB
  obtain ⟨headA, seedA, initA, seedCount, readyA, seedShapeA⟩ := a.caller.seed_loop roomA throughCopyA copyResultA
  obtain ⟨headB, seedB, initB, _, readyB, seedShapeB⟩ := b.caller.seed_loop roomB throughCopyB copyResultB
  have seeds := seed_agree (copyResultA.pc.trans copyResultB.pc.symm)
    (copyResultA.scratch.trans (p.scratchAddress.trans copyResultB.scratch.symm))
    (copyResultA.output.trans (p.outputAddress.trans copyResultB.output.symm))
  have all : ((firstA ++ keyEventsA) ++ copyEventsA) ++ seedA =
      ((firstB ++ keyEventsB) ++ copyEventsB) ++ seedB := by rw [start, keys, copies, seedShapeA, seedShapeB, seeds]
  refine ⟨headA, headB, _, throughCopyA.append initA, all.symm ▸ throughCopyB.append initB, readyA, readyB, ?_, ?_⟩
  · intro r hr
    rw [shapeA,keyShapeA,copyShapeA,seedShapeA]
    simp only [append]
    have seedPC : (seedHeaderState copyA).pc = routineAddress base expand + 0xb0#64 := by
      change copyA.pc + 20#64 = _
      rw [copyResultA.pc,BitVec.add_assoc];rfl
    exact ⟨⟨⟨preSafe hr,expandKeySafe pathA.1 hr,keyGood rfl keyLen keyTraceA hr⟩,
      infoSafe keyResultA.pc hr,copySafe (.inl rfl) hr _ _ _⟩,
      seedHeaderSafe copyResultA.pc hr,seedRegisterSafe seedPC hr⟩
  change (((firstA ++ keyEventsA) ++ copyEventsA) ++ seedA).length ≤ _
  simp only [startBound,List.length_append]
  omega

private theorem exit_agree {a b : CPU} (pc : a.pc = b.pc) (zeroPC : (loopState a).pc = (loopState b).pc) :
    runOpsEvents loopCode a ++ runOpsEvents successCode (loopState a) =
      runOpsEvents loopCode b ++ runOpsEvents successCode (loopState b) := by
  rw [loop_agree pc]
  change _ ++ [[Access.fetch (loopState a).pc 2]] = _ ++ [[Access.fetch (loopState b).pc 2]]
  rw [zeroPC]


theorem pair {base : Addr} {a b : ExpandInvocation base} (same : a.Public b)
    (keyLen : a.prk.bytes.size = 32) (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ outA outB events, ProgramExecution base a.state events outA ∧ ProgramExecution base b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) ∧
      Guarded base events ∧ events.length ≤ pairBound a.prk.bytes.size a.info.bytes.size a.length := by
  let limit := hkdfBlockCount a.length
  let limitB := hkdfBlockCount b.length
  have p := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 208#64) same.2.1
  have status := ExpandInvocation.status_public same
  have ok := status.symm.trans success
  have roomA := expand_room_of_status success
  have roomB := expand_room_of_status ok
  have limits : limit = limitB := congrArg hkdfBlockCount p.length
  obtain ⟨startA, startB, front, runA, runB, initA, initB, frontSafe, frontBound⟩ := seedPair same keyLen success
  have loops (fuel index : Nat) (done : index + fuel = limit) (headA headB : CPU) (events : List (List Access))
      (guarded : Guarded base events) (left : ProgramExecution base a.state events headA) (right : ProgramExecution base b.state events headB)
      (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
      (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index) :
      ∃ stopA stopB trace, ProgramExecution base a.state trace stopA ∧ ProgramExecution base b.state trace stopB ∧
        LoopInvariant base a.buffers a.state stopA a.prk a.info a.length limit ∧
        LoopInvariant base b.buffers b.state stopB b.prk b.info b.length limitB ∧
        Guarded base trace ∧ trace.length ≤ events.length + fuel * expandBlockBound a.info.bytes.size := by
    induction fuel generalizing index headA headB events with
    | zero =>
      have last : index = limit := by omega
      exact ⟨headA, headB, events, left, right, last ▸ invA, (last.trans limits) ▸ invB,guarded,by simp⟩
    | succ fuel ih =>
      have anotherA : index < limit := by omega
      have anotherB : index < limitB := limits ▸ anotherA
      obtain ⟨nextA, xs, stepA, costA, nextInvA, ⟨tA⟩⟩ := a.caller.expand_block roomA left invA anotherA
      obtain ⟨nextB, ys, stepB, _, nextInvB, ⟨tB⟩⟩ := b.caller.expand_block roomB right invB anotherB
      have steps := tA.same_trace tB invA invB p stack
      obtain ⟨stop,stopB,total,exec,execB,final,finalB,safe,cost⟩ := ih (index + 1) (by omega) nextA nextB (events ++ xs)
        (fun r hr => append.mpr ⟨guarded r hr,blockSafe invA roomA anotherA tA hr⟩)
        (left.append stepA) (right.append (steps.symm ▸ stepB)) nextInvA nextInvB
      refine ⟨stop,stopB,total,exec,execB,final,finalB,safe,?_⟩
      rw [List.length_append] at cost
      rw [Nat.succ_mul]
      omega
  obtain ⟨stopA, stopB, trace, bodyA, bodyB, invA, invB, bodySafe, loopBound⟩ :=
    loops limit 0 (Nat.zero_add _) startA startB front frontSafe runA runB initA initB
  obtain ⟨outA, tailA, backA, exitBound, resultA, shapeA⟩ := a.caller.leave_loop roomA bodyA invA success
  obtain ⟨outB, tailB, backB, _, resultB, shapeB⟩ := b.caller.leave_loop roomB bodyB invB ok
  have pcA : (loopState stopA).pc = routineAddress base expand + 0x1ca#64 := by
    simpa only [limit, Nat.lt_irrefl, if_false] using invA.guard_path roomA (Nat.le_refl limit)
  have pcB : (loopState stopB).pc = routineAddress base expand + 0x1ca#64 := by
    simpa only [limitB, Nat.lt_irrefl, if_false] using invB.guard_path roomB (Nat.le_refl limitB)
  have exits := exit_agree (invA.pc.trans invB.pc.symm) (pcA.trans pcB.symm)
  have tails : tailA = tailB := by rw [shapeA, shapeB, exits, stack]
  refine ⟨outA, outB, trace ++ tailA, bodyA.append backA, bodyB.append (tails.symm ▸ backB), resultA, resultB, ?_, ?_⟩
  · intro r hr
    rw [shapeA,append,append,append]
    exact ⟨bodySafe r hr,⟨loopSafe invA.pc hr,successSafe pcA hr⟩,backSafe hr⟩
  rw [List.length_append]
  unfold pairBound
  unfold limit at loopBound
  omega

#print axioms pair

end Quic.ExpandLabel.RISCV64.ABI
