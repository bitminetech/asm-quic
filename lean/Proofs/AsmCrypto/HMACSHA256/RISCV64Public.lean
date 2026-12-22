import Proofs.AsmCrypto.HMACSHA256.RISCV64EntryExecution

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference

structure EntryPublic (s t : CPU) (keyA keyB messageA messageB : ByteList) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  key : s.reg 10#5 = t.reg 10#5
  message : s.reg 11#5 = t.reg 11#5
  scratch : s.reg 12#5 = t.reg 12#5
  mac : s.reg 13#5 = t.reg 13#5
  keyOffset : keyA.offset = keyB.offset
  keyCount : keyA.bytes.size = keyB.bytes.size
  messageOffset : messageA.offset = messageB.offset
  messageCount : messageA.bytes.size = messageB.bytes.size

private theorem preparation_same_trace {base : Addr} {s t : CPU} {keyA keyB messageA messageB : ByteList}
    {xs ys : List (List Access)} {capacity : Nat}
    (one : EntryPreparationTrace base s keyA messageA capacity xs)
    (two : EntryPreparationTrace base t keyB messageB capacity ys)
    (agree : EntryPublic s t keyA keyB messageA messageB) : xs = ys := by
  obtain ⟨calledA, afterA, eventsA, pcA, spA, inA, outA, keyTraceA, stackA, srcA, dstA, traceA⟩ := one
  obtain ⟨calledB, afterB, eventsB, pcB, spB, inB, outB, keyTraceB, stackB, srcB, dstB, traceB⟩ := two
  have spOff := congrArg (· - 176#64) agree.sp
  have sameKey := key_same_trace keyTraceA keyTraceB (pcA.trans pcB.symm)
    (spA.trans (spOff.trans spB.symm)) (inA.trans (agree.key.trans inB.symm))
    (outA.trans (spOff.trans outB.symm)) agree.keyOffset agree.keyCount
  have sameEntry : entryBeforeKeyEvents base s (BitVec.ofNat 64 capacity) =
      entryBeforeKeyEvents base t (BitVec.ofNat 64 capacity) := by
    simp only [entryBeforeKeyEvents, entryFrontEvents, agree.pc, agree.sp, agree.scratch, agree.message]
  have sameInner : entryInnerEvents base afterA messageA = entryInnerEvents base afterB messageB := by
    simp only [entryInnerEvents, stackA, stackB, agree.sp, srcA, srcB, agree.message, dstA, dstB,
      agree.scratch, agree.messageOffset, agree.messageCount]
  rw [traceA, traceB, sameEntry, sameKey, sameInner]

theorem entry_same_trace {base : Addr} {s t : CPU} {keyA keyB messageA messageB : ByteList}
    {xs ys : List (List Access)} {capacity : Nat}
    (one : EntryTrace base s keyA messageA capacity xs)
    (two : EntryTrace base t keyB messageB capacity ys)
    (agree : EntryPublic s t keyA keyB messageA messageB) : xs = ys := by
  by_cases small : capacity < 96 + messageA.bytes.size
  · have other : capacity < 96 + messageB.bytes.size := agree.messageCount ▸ small
    simp only [EntryTrace, if_pos small] at one
    simp only [EntryTrace, if_pos other] at two
    rw [one, two]
    simp only [entrySmallEvents, entryFrontEvents, entryReturnEvents, agree.pc, agree.sp,
      agree.scratch, agree.message]
  · have other : ¬ capacity < 96 + messageB.bytes.size := agree.messageCount ▸ small
    simp only [EntryTrace, if_neg small] at one
    simp only [EntryTrace, if_neg other] at two
    obtain ⟨finishA, beforeA, eventsA, prepA, pcA, spA, inA, kA, outA, hashA, traceA⟩ := one
    obtain ⟨finishB, beforeB, eventsB, prepB, pcB, spB, inB, kB, outB, hashB, traceB⟩ := two
    have before := preparation_same_trace prepA prepB agree
    have spOff := congrArg (· - 176#64) agree.sp
    have hashes := finish_same_trace hashA hashB (pcA.trans pcB.symm)
      (spA.trans (spOff.trans spB.symm))
      (inA.trans ((congrArg (· + 8#64) agree.scratch).trans inB.symm))
      (kA.trans (spOff.trans kB.symm)) (outA.trans (agree.mac.trans outB.symm)) rfl
      (by simp only [hmacInner_length, agree.messageCount])
    rw [traceA, traceB, before, hashes]
    simp only [entrySuccessReturnEvents, entryReturnEvents, agree.sp]

end Crypto.HMACSHA256.RISCV64
