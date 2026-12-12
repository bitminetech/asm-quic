import Expected.QuicCidIsX86_64Baseline
import Proofs.QuicCidIsX86_64
import Proofs.QuicEqualX86_64
import Proofs.QuicCidIsReference

namespace Quic.CidIs.X86_64

open X86 Quic.Put24.Contract
open Quic.Equal (Address address)
set_option maxHeartbeats 2000000

private theorem tailAddress (os : OS) (load : Load os.profile)
    (identity : load.linkedEntry = os.linkedEntries.1) :
    tailPC load.actualEntry = destination load := by
  rw [load.entryIdentity, identity]
  have constant : os.linkedEntries.1 - 19792 = os.linkedEntries.2 := by
    cases os <;> decide +kernel
  unfold tailPC destination
  rw [← constant]
  bv_omega

private theorem composedFrame (s mid t : Cpu) (first : ambient mid = ambient s)
    (last : Equal.X86_64.ambient t = Equal.X86_64.ambient mid) :
    ambient t = ambient s := by
  have mask := congrArg (fun cpu : Cpu => {cpu with regs := {cpu.regs with rcx := 0}}) last
  exact mask.trans first

theorem checkedTransfer (os : OS) (load : Load os.profile) (s : Cpu) (admitted : Admitted os load s) :
    ∃ t, Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
      t.rip = load.actualCall + 5 ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      visibleMemory s t ∧ ambient t = ambient s ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 10 * (count s).toNat + 21 ∧
      transfer (os := os) load s (publicTrace load.actualEntry (destination load) s) t := by
  have prefixes := checkedPrefix load.actualEntry s admitted.toEntry
  by_cases compare : compares s
  · rw [if_pos compare] at prefixes
    obtain ⟨mid, firstRun, pc, live, sameMem, a, b, n, out, sp, frame⟩ := prefixes
    have lengths := compare.1
    have bound := compare.2
    have target : mid.rip = destination load := pc.trans (tailAddress os load admitted.linked)
    have ready : Equal.X86_64.Entry (destination load) mid :=
      ⟨target, live, by simpa [sameMem] using admitted.tailImage, admitted.loopTarget,
        admitted.exitTarget, by simpa [sameMem, sp] using admitted.ret,
        by simpa [out] using admitted.tailApart, by simpa [out, sp] using admitted.stackApart⟩
    obtain ⟨t, secondRun, secondBound, ret, running, status, _, _, _, _, _, resultSP, _, _,
      frameAfter, _, _, written⟩ := Equal.X86_64.fetchedCall (destination load) mid ready
    have sameTrace : Equal.X86_64.traceAt (destination load) mid =
        [Equal.X86_64.atOffset (destination load) 0 (some (s.regs.rsi, 8)),
          Equal.X86_64.atOffset (destination load) 3] ++
        Equal.X86_64.loopTrace (destination load) s.regs.rdi (payload s) s.regs.rcx s.regs.rsp (count s).toNat := by
      simp [Equal.X86_64.traceAt, Equal.X86_64.entryTrace, sameMem, a, b, n, out, sp, count]
    have equalNat : (count s).toNat = (extent s).toNat := congrArg BitVec.toNat lengths
    refine ⟨t, ?_, ?_, running, status, ?_, ?_, composedFrame s mid t frame frameAfter, ?_, ?_⟩
    · unfold publicTrace
      rw [if_pos compare, ← sameTrace, ← List.append_assoc]
      exact .tail firstRun target secondRun
    · simpa [sameMem, sp, admitted.continuation] using ret
    · simpa [sp] using resultSP
    · unfold visibleMemory
      rw [referenceCompare equalNat bound]
      simpa [sameMem, a, b, n, out, count] using written
    · unfold publicTrace
      rw [if_pos compare, ← sameTrace, List.length_append, List.length_append]
      rw [sameMem, n] at secondBound
      change (Equal.X86_64.traceAt (destination load) mid).length = 10 * (count s).toNat + 12 at secondBound
      simp [prefixTrace, boundTrace, lengths, takeTailTrace, secondBound]
      omega
    · refine ⟨fun no => (no compare).elim, fun _ => ⟨_, _, mid, firstRun, ready, secondRun, ?_⟩⟩
      simp only [publicTrace, if_pos compare, sameTrace, List.append_assoc]
  · rw [if_neg compare] at prefixes
    obtain ⟨t, run, ret, live, zero, sp, written, frame⟩ := prefixes
    have mismatch : ¬ ((count s).toNat = (extent s).toNat ∧
        (count s).toNat ≤ CidPut.wireLimit) :=
      fun h => compare ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩
    refine ⟨t, ?_, ret.trans admitted.continuation, live, zero, sp, ?_, frame, ?_, ?_⟩
    · simpa [publicTrace, compare] using Invocation.direct (callee := destination load) run
    · simpa [visibleMemory, referenceMismatch mismatch] using written
    · by_cases lengths : count s = extent s <;>
        simp [publicTrace, compare, lengths, prefixTrace, boundTrace, returnTrace] <;> omega
    · refine ⟨fun _ => ⟨_, run, ?_⟩, fun yes => (compare yes).elim⟩
      simp only [publicTrace, if_neg compare]

private theorem checkedCall (os : OS) : CallExpected os := by
  intro load s admitted
  obtain ⟨t, run, rip, live, status, sp, mem, frame, len, _⟩ := checkedTransfer os load s admitted
  exact ⟨t, run, rip, live, status, sp, mem, frame, len⟩

theorem linuxCall : LinuxExpected := checkedCall .linux
theorem windowsCall : WindowsExpected := checkedCall .windows
theorem macosCall : MacosExpected := checkedCall .macos

end Quic.CidIs.X86_64
