import Proofs.AsmCrypto.HKDFSHA256.ARM64ExtractCall
import Proofs.AsmCrypto.HMACSHA256.ARM64Bounds

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (EntryPublic routineAddress entryStepBound Addr NativeExecution EntryTrace entry_trace_step_bound decodedEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem callee_public (base : Addr) {s t : Arm64.State} {a b c d : ByteList}
    (same : EntryPublic s t a b c d) : EntryPublic (extractCallee base s) (extractCallee base t) a b c d := by
  refine ⟨rfl, congrArg (· - 16#64) same.sp, rfl, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simpa [extractCallee, Arm64.Reg.x0] using same.key
  · simpa [extractCallee, Arm64.Reg.x1] using same.message
  · simpa [extractCallee, Arm64.Reg.x2] using same.scratch
  · simpa [extractCallee, Arm64.Reg.x3] using same.mac

def events (base : Addr) (s : Arm64.State) (inner : List InstructionObservation) :=
  extractEntryEvents base s.sp ++
    (inner ++ extractReturnEvents (routineAddress base extract + 12#64) (extractStack s) (s.readReg64 .lr))

theorem serial {base : Addr} {s : Arm64.State} {salt ikm : ByteList} {n m cap : Nat}
    (call : ExtractCall base s salt ikm n m cap) :
    ∃ out inner, NativeExecution base s (events base s inner) out ∧
      ExtractResult base s out salt ikm cap (fun _ => True) ∧
      EntryTrace base (extractCallee base s) salt ikm cap inner ∧
      (events base s inner).length ≤ entryStepBound salt.bytes.size ikm.bytes.size + 5 := by
  obtain ⟨serial, middle, inner, ran, value, trace, stack, link, returnWord, _, aligned, rd0, rd8⟩ :=
    extract_serial call
  have alignment : (extractStack s).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned s.sp 16 call.stackAligned (by decide)
      (Nat.le_trans (by decide : 16 ≤ 816) call.stackAvailable)
  have first := extract_entry_events base s call.pc
    (by
      change ((s.sp &&& 15#64) == 0#64) = true
      rw [Crypto.HMACSHA256.ARM64.stack_mask _ call.stackAligned]
      rfl)
    (Crypto.HMACSHA256.ARM64.stack_mask _ alignment) call.writeFirst call.writeSecond
  have last := extract_return_events middle aligned rd0 rd8
  change Crypto.HMACSHA256.ARM64.NativeExecution base s
    (Crypto.HMACSHA256.ARM64.decodedEvents extractEntryCode s ++
      (inner ++ Crypto.HMACSHA256.ARM64.decodedEvents extractReturnCode middle)) serial at ran
  rw [first, last, returnWord, stack, link] at ran
  refine ⟨serial,inner,ran,value,trace,?_⟩
  have bound := entry_trace_step_bound trace
  have a (x y) : (extractEntryEvents x y).length = 3 := rfl
  have b (x y z) : (extractReturnEvents x y z).length = 2 := rfl
  simp only [events,List.length_append,a,b]
  omega

theorem events_equal {base : Addr} {s t : Arm64.State} {a b c d : ByteList} {cap : Nat} {left right}
    (same : EntryPublic s t a b c d)
    (l : EntryTrace base (extractCallee base s) a c cap left)
    (r : EntryTrace base (extractCallee base t) b d cap right) :
    events base s left = events base t right := by
  have inner := l.same_trace r (callee_public base same)
  simp only [events,extractStack,same.sp,same.link,inner]

end Crypto.HKDFSHA256.ARM64
