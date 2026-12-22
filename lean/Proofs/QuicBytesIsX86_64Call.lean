import Expected.QuicBytesIsX86_64Baseline
import Proofs.QuicBytesIsX86_64
import Proofs.QuicEqualX86_64

namespace Quic.BytesIs.X86_64

open X86 Quic.Put24.Contract
open Quic.Equal (Address address)
set_option maxHeartbeats 2000000

private theorem tailAddress (os : OS) (load : Load os.profile)
    (identity : load.linkedEntry = os.linkedEntries.1) :
    tailPC load.actualEntry = destination load := by
  rw [load.entryIdentity, identity]
  have constant : os.linkedEntries.1 - 7392 = os.linkedEntries.2 := by
    cases os <;> decide +kernel
  unfold tailPC destination
  rw [← constant]
  bv_omega

private theorem composedFrame (s mid t : Cpu) (first : ambient mid = ambient s)
    (last : Equal.X86_64.ambient t = Equal.X86_64.ambient mid) :
    ambient t = ambient s := by
  have mask := congrArg (fun cpu : Cpu => {cpu with regs := {cpu.regs with rcx := 0}}) last
  exact mask.trans first

structure DirectEntry (start dest returnAddr : Address) (s : Cpu) : Prop extends
    Entry start s where
  targetAddress : tailPC start = dest
  continuation : s.mem.readSize .q s.regs.rsp = returnAddr
  tailImage : Equal.X86_64.HasImage dest s.mem
  loopTarget : canonical (address dest 9) = true
  exitTarget : canonical (address dest 38) = true
  tailApart : ∀ i, i < 8 → ∀ j, j < 68 →
    address s.regs.r8 i ≠ address dest j

def transferAt (start dest : Address) (s : Cpu) (events : List Equal.Registered.Event) (t : Cpu) : Prop :=
  (count s ≠ extent s → ∃ trace, Executes start trace s t ∧ events = trace) ∧
  (count s = extent s → ∃ headTrace suffix mid,
    Executes start headTrace s mid ∧
    Equal.X86_64.Entry dest mid ∧
    Equal.X86_64.Executes dest suffix mid t ∧
    events = headTrace ++ suffix)

theorem directTransfer (start dest continuation : Address) (s : Cpu) (admitted : DirectEntry start dest continuation s) :
    ∃ t, Invocation start dest (publicTrace start dest s) s t ∧
      t.rip = continuation ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      visibleMemory s t ∧ ambient t = ambient s ∧ t.flags.df = s.flags.df ∧
      (publicTrace start dest s).length ≤ 10 * (count s).toNat + 21 ∧
      transferAt start dest s (publicTrace start dest s) t := by
  have prefixes := prefixWithDF start s admitted.toEntry
  by_cases lengths : count s = extent s
  · rw [if_pos lengths] at prefixes
    obtain ⟨mid, firstRun, pc, live, sameMem, a, b, n, out, sp, frame, df⟩ := prefixes
    have target : mid.rip = dest := pc.trans admitted.targetAddress
    have ready : Equal.X86_64.Entry dest mid :=
      ⟨target, live, by simpa [sameMem] using admitted.tailImage, admitted.loopTarget,
        admitted.exitTarget, by simpa [sameMem, sp] using admitted.ret,
        by simpa [out] using admitted.tailApart, by simpa [out, sp] using admitted.stackApart⟩
    obtain ⟨t, secondRun, secondBound, ret, running, status, _, _, _, _, _, resultSP, _, flags,
      frameAfter, _, _, written⟩ := Equal.X86_64.fetchedCall dest mid ready
    have sameTrace : Equal.X86_64.traceAt dest mid =
        [Equal.X86_64.atOffset dest 0 (some (s.regs.rsi, 8)),
          Equal.X86_64.atOffset dest 3] ++
        Equal.X86_64.loopTrace dest s.regs.rdi s.regs.rdx s.regs.r8 s.regs.rsp (count s).toNat := by
      simp [Equal.X86_64.traceAt, Equal.X86_64.entryTrace, sameMem, a, b, n, out, sp, count]
    have equalNat : (count s).toNat = (extent s).toNat := congrArg BitVec.toNat lengths
    refine ⟨t, ?_, ?_, running, status, ?_, ?_, composedFrame s mid t frame frameAfter,
      (congrArg Flags.df flags).trans df, ?_, ?_⟩
    · unfold publicTrace
      rw [if_pos lengths, ← sameTrace, ← List.append_assoc]
      exact .tail firstRun target secondRun
    · simpa [sameMem, sp, admitted.continuation] using ret
    · simpa [sp] using resultSP
    · unfold visibleMemory
      rw [reference, if_pos equalNat]
      simpa [sameMem, a, b, n, out, count] using written
    · unfold publicTrace
      rw [if_pos lengths, ← sameTrace, List.length_append, List.length_append]
      rw [sameMem, n] at secondBound
      change (Equal.X86_64.traceAt dest mid).length = 10 * (count s).toNat + 12 at secondBound
      simp [prefixTrace, takeTailTrace, secondBound]
      omega
    · refine ⟨fun no => (no lengths).elim, fun _ => ⟨_, _, mid, firstRun, ready, secondRun, ?_⟩⟩
      simp only [publicTrace, if_pos lengths, sameTrace, List.append_assoc]
  · rw [if_neg lengths] at prefixes
    obtain ⟨t, run, ret, live, zero, sp, written, frame, df⟩ := prefixes
    have nats : (count s).toNat ≠ (extent s).toNat := fun h => lengths (BitVec.eq_of_toNat_eq h)
    refine ⟨t, ?_, ret.trans admitted.continuation, live, zero, sp, ?_, frame, df, ?_, ?_⟩
    · simpa [publicTrace, lengths] using Invocation.direct (callee := dest) run
    · simpa [visibleMemory, reference, nats] using written
    · simp [publicTrace, lengths, prefixTrace, returnTrace]
    · refine ⟨fun _ => ⟨_, run, ?_⟩, fun yes => (lengths yes).elim⟩
      simp only [publicTrace, if_neg lengths]

theorem checkedTransfer (os : OS) (load : Load os.profile) (s : Cpu) (admitted : Admitted os load s) :
    ∃ t, Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
      t.rip = load.actualCall + 5 ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      visibleMemory s t ∧ ambient t = ambient s ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 10 * (count s).toNat + 21 ∧
      transfer (os := os) load s (publicTrace load.actualEntry (destination load) s) t := by
  obtain ⟨t,a,b,c,d,f,g,h,_,i,j⟩ := directTransfer _ _ _ s ⟨admitted.toEntry,tailAddress os load admitted.linked,admitted.continuation,
    admitted.tailImage,admitted.loopTarget,admitted.exitTarget,admitted.tailApart⟩
  exact ⟨t,a,b,c,d,f,g,h,i,j⟩

private theorem checkedCall (os : OS) : CallExpected os := by
  intro load s admitted
  obtain ⟨t, run, rip, live, status, sp, mem, frame, len, _⟩ := checkedTransfer os load s admitted
  exact ⟨t, run, rip, live, status, sp, mem, frame, len⟩

theorem linuxCall : LinuxExpected := checkedCall .linux
theorem windowsCall : WindowsExpected := checkedCall .windows
theorem macosCall : MacosExpected := checkedCall .macos

end Quic.BytesIs.X86_64
