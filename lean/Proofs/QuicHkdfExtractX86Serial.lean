import Proofs.AsmCrypto.HKDFSHA256.X86ExtractCall
import Proofs.AsmCrypto.HMACSHA256.X86Bounds

namespace Crypto.HKDFSHA256.X86_64

open Crypto.Reference Crypto.Baseline
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (EntryPublic routineAddress entryStepBound entryNativeEvents entry_native_events_equal entry_native_step_bound LinkedExecution
  staticEvents rangeEvents releaseFrame release_step)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def extractEntryEvents (pc sp : Val) : List Event :=
  staticEvents pc extractEntryCode [[], [⟨true, sp - 16#64, 8⟩]]

def extractReturnEvents (pc sp : Val) : List Event :=
  staticEvents pc extractReturnCode [[], [⟨false, sp + 8#64, 8⟩]]

private theorem entry_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractEntryCode s = extractEntryEvents s.rip (s.regs.get .rsp) := by
  have address : (enterStack s).regs.get .rsp - 8#64 = s.regs.get .rsp - 16#64 := by
    rw [enterStack_rsp s live, BitVec.sub_sub]
    rfl
  change [(s.rip, extractEntryCode[0]!, []),
    ((enterStack s).rip, extractEntryCode[1]!, ([⟨true, (enterStack s).regs.get .rsp - 8#64, 8⟩] : List DataAccess))] = _
  rw [address, enterStack_PC s live]
  rfl

private theorem return_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractReturnCode s = extractReturnEvents s.rip (s.regs.get .rsp) := by
  let middle := step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s
  change [(s.rip, extractReturnCode[0]!, []),
    (middle.rip, extractReturnCode[1]!, ([⟨false, middle.regs.get .rsp, 8⟩] : List DataAccess))] = _
  dsimp only [middle]
  rw [release_step _ _ _ live]
  simp [extractReturnEvents, staticEvents, extractReturnCode, releaseFrame, Regs.get_set_same,
    Crypto.HMACSHA256.X86_64.rangeAddresses]

private theorem callee_public (base : Val) {s t : Cpu} {saltA saltB ikmA ikmB : ByteList}
    (l : s.ms = none) (r : t.ms = none) (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · rw [extractCallee_stack base s l, extractCallee_stack base t r, same.stack]
  · rw [extractCallee_reg base s .rdi (by decide) l, extractCallee_reg base t .rdi (by decide) r, same.key]
  · rw [extractCallee_reg base s .rsi (by decide) l, extractCallee_reg base t .rsi (by decide) r, same.message]
  · rw [extractCallee_reg base s .rdx (by decide) l, extractCallee_reg base t .rdx (by decide) r, same.scratch]
  · rw [extractCallee_reg base s .rcx (by decide) l, extractCallee_reg base t .rcx (by decide) r, same.output]

def events (base : Val) (s : Cpu) (salt ikm : ByteList) (cap : Nat) : List Event :=
  extractEntryEvents (routineAddress base extract) (s.regs.get .rsp) ++
    entryNativeEvents base (extractCallee base s) salt ikm cap ++
    extractReturnEvents (routineAddress base extract + 9#64) (s.regs.get .rsp - 8#64)

theorem serial {base : Val} {s : Cpu} {salt ikm : ByteList} {n m cap : Nat} {a : Authority}
    (call : ExtractCall base s salt ikm n m cap a) :
    ∃ out, LinkedExecution base a s (events base s salt ikm cap) out ∧
      ExtractResult base s out salt ikm cap (fun _ => True) ∧
      (events base s salt ikm cap).length ≤ entryStepBound salt.bytes.size ikm.bytes.size + 4 := by
  obtain ⟨out,middle,ran,value,stack,link,live⟩ := extract_serial call
  unfold extractEvents at ran
  rw [entry_events s call.live, return_events middle live, call.pc, stack, link] at ran
  refine ⟨out,ran,value,?_⟩
  have bound := entry_native_step_bound base (extractCallee base s) salt ikm cap
  have a (x y) : (extractEntryEvents x y).length = 2 := rfl
  have b (x y) : (extractReturnEvents x y).length = 2 := rfl
  simp only [events,List.length_append,a,b]
  omega

theorem events_equal {base : Val} {s t : Cpu} {saltA saltB ikmA ikmB : ByteList} {cap : Nat}
    (l : s.ms = none) (r : t.ms = none) (same : EntryPublic s t saltA saltB ikmA ikmB) :
    events base s saltA ikmA cap = events base t saltB ikmB cap := by
  unfold events
  rw [entry_native_events_equal (callee_public base l r same),same.stack]

end Crypto.HKDFSHA256.X86_64
