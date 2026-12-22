import Proofs.AsmCrypto.HKDFSHA256.RISCV64ExtractCall
import Proofs.AsmCrypto.HMACSHA256.RISCV64Public
import Proofs.QuicHkdfExtractRISCV64Path

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.Reference Crypto.Baseline
open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (EntryPublic routineAddress entryStepBound entry_same_trace EntryTrace runOpsEvents ProgramExecution)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def extractEntryEvents (pc sp : Addr) : List (List Access) :=
  [[.fetch pc 2], [.fetch (pc + 2#64) 2, .write (sp - 16#64) .double], [.fetch (pc + 4#64) 4]]

def extractReturnEvents (pc sp : Addr) : List (List Access) :=
  [[.fetch pc 2, .read sp .double], [.fetch (pc + 2#64) 2], [.fetch (pc + 4#64) 2]]

private theorem entry_events (s : CPU) :
    runOpsEvents extractEntryCode s = extractEntryEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractEntryCode, extractEntryEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, reg_put, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem return_events (s : CPU) :
    runOpsEvents extractReturnCode s = extractReturnEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractReturnCode, extractReturnEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, Width.load, BitVec.add_assoc]

private theorem callee_public (base : Addr) {s t : CPU} {saltA saltB ikmA ikmB : ByteList}
    (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simp only [extractCallee_sp, extractStack, same.sp]
  · simp only [extractCallee_link]
  · simpa only [extractCallee_reg base _ 10#5 (by decide) (by decide) (by decide)] using same.key
  · simpa only [extractCallee_reg base _ 11#5 (by decide) (by decide) (by decide)] using same.message
  · simpa only [extractCallee_reg base _ 12#5 (by decide) (by decide) (by decide)] using same.scratch
  · simpa only [extractCallee_reg base _ 13#5 (by decide) (by decide) (by decide)] using same.mac

def events (base : Addr) (s : CPU) (inner : List (List Access)) :=
  extractEntryEvents (routineAddress base extract) (s.reg 2#5) ++ inner ++
    extractReturnEvents (routineAddress base extract + 8#64) (extractStack s)

theorem serial {base : Addr} {s : CPU} {salt ikm : ByteList} {n m cap : Nat}
    (call : ExtractCall base s salt ikm n m cap) :
    ∃ out inner, ProgramExecution base s (events base s inner) out ∧
      ExtractResult base s out salt ikm cap (fun _ => True) ∧
      EntryTrace base (extractCallee base s) salt ikm cap inner ∧
      (events base s inner).length ≤ entryStepBound salt.bytes.size ikm.bytes.size cap + 6 := by
  obtain ⟨out,middle,inner,ran,result,trace,stack,link,bound⟩ := extract_serial call
  change ProgramExecution base s
    (runOpsEvents extractEntryCode s ++ inner ++ runOpsEvents extractReturnCode middle) out at ran
  rw [entry_events, return_events, call.pc, stack, link] at ran
  refine ⟨out,inner,ran,result,trace,?_⟩
  simp only [events,extractEntryEvents,extractReturnEvents,List.length_cons,List.length_nil,List.length_append]
  omega

theorem events_equal {base : Addr} {s t : CPU} {a b c d : ByteList} {cap : Nat} {left right}
    (same : EntryPublic s t a b c d)
    (l : EntryTrace base (extractCallee base s) a c cap left)
    (r : EntryTrace base (extractCallee base t) b d cap right) :
    events base s left = events base t right := by
  have inner := entry_same_trace l r (callee_public base same)
  simp only [events,extractStack,same.sp,inner]

end Crypto.HKDFSHA256.RISCV64
