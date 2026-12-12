import Expected.QuicCidIsARM64Baseline
import Proofs.QuicCidIsARM64
import Proofs.QuicEqualARM64
import Proofs.QuicCidIsReference

namespace Quic.CidIs.ARM64

open Arm64 Quic.Put24.Contract
set_option maxHeartbeats 2000000

theorem measuredJump : decode jumpWord = some (.b jumpDelta) := by decide +kernel

private theorem tailAddress (os : OS) (load : Load os.profile)
    (identity : load.linkedEntry = os.linkedEntries.1) :
    tailPC load.actualEntry jumpDelta = destination load := by
  rw [load.entryIdentity, identity]
  have constant : os.linkedEntries.1 + 36 + jumpDelta = os.linkedEntries.2 := by
    cases os <;> decide +kernel
  unfold tailPC site destination
  change os.linkedEntries.1 + load.slide + 36 + jumpDelta = os.linkedEntries.2 + load.slide
  rw [← constant]
  ac_rfl

private theorem frameTrans {s t u : State} (first : Equal.ARM64.Frame s t)
    (second : Equal.ARM64.Frame t u) : Equal.ARM64.Frame s u := by
  obtain ⟨f, fa⟩ := first
  obtain ⟨g, ga⟩ := second
  refine ⟨fun i high => (g i high).trans (f i high), ?_⟩
  rw [← fa, ← ga]

private theorem preserveLink {s t : State} (frame : Equal.ARM64.Frame s t) :
    t.readReg64 .lr = s.readReg64 .lr := frame.1 30 (by decide)

theorem checkedTransfer (os : OS) (load : Load os.profile) (s : State) (admitted : Admitted os load s) :
    ∃ t, Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
      t.pc = load.actualCall + 4 ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      visibleMemory s t ∧ Equal.ARM64.Frame s t ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 7 * (count s).toNat + 21 ∧
      transfer (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t := by
  have prefixes := checkedPrefix load.actualEntry jumpWord jumpDelta s admitted.toEntry
  by_cases compare : compares s
  · rw [if_pos compare] at prefixes
    obtain ⟨mid, firstRun, pc, live, sameMem, a, b, n, out, frame⟩ := prefixes
    have lengths := compare.1
    have bound := compare.2
    have target : mid.pc = destination load := pc.trans (tailAddress os load admitted.linked)
    have ready : Equal.ARM64.Entry (destination load) mid := by
      refine ⟨target, live, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sameMem]
        exact admitted.tailImage
      · simpa [Equal.ARM64.getCount, sameMem, n] using admitted.firstRead
      · intro i h
        apply (show mid.mem.canRead (Equal.address (Equal.ARM64.getA mid) i) 1 = true from ?_)
        rw [Equal.ARM64.getA, sameMem, a]
        apply admitted.firstSpan
        simpa [Equal.ARM64.getCount, sameMem, n, count, spanCount, compare] using h
      · intro i h
        simp only [Equal.ARM64.getCount, sameMem, n] at h
        change i < (count s).toNat at h
        simpa [Equal.ARM64.getB, sameMem, b] using admitted.secondSpan i (by simpa [spanCount, compare] using h)
      · simpa [Equal.ARM64.getOutput, sameMem, out] using admitted.outputWrite
      · simpa [Equal.ARM64.getOutput, out] using admitted.tailApart
    obtain ⟨t, secondRun, secondBound, ret, running, status, _, _, _, written, returned, _⟩ :=
      Equal.ARM64.fetchedCall (destination load) mid ready
    have sameTrace : Equal.ARM64.traceAt (destination load) mid =
        [(destination load, some (s.readReg64 .x1, 8), none),
            (Equal.ARM64.site (destination load) 1, none, none)] ++
          Equal.ARM64.loopTrace (destination load) (s.readReg64 .x0) (payload s)
            (s.readReg64 .x3) (count s).toNat := by
      simp [Equal.ARM64.traceAt, Equal.ARM64.entryTrace, Equal.ARM64.getCount,
        Equal.ARM64.getA, Equal.ARM64.getB, Equal.ARM64.getOutput, sameMem, a, b, n, out, count]
    have equalNat : (count s).toNat = (extent s).toNat := congrArg BitVec.toNat lengths
    refine ⟨t, ?_, ret.trans ((preserveLink frame).trans admitted.continuation),
      running, ?_, ?_, frameTrans frame returned, ?_, ?_⟩
    · unfold publicTrace
      rw [if_pos compare, ← sameTrace, ← List.append_assoc]
      exact .tail firstRun target secondRun
    · simpa [Equal.ARM64.getA, Equal.reference] using status
    · unfold visibleMemory
      rw [referenceCompare equalNat bound]
      simpa [Equal.ARM64.getA, Equal.ARM64.getB, Equal.ARM64.getCount, Equal.ARM64.getOutput,
        sameMem, a, b, n, out, count] using written
    · unfold publicTrace
      rw [if_pos compare, ← sameTrace, List.length_append, List.length_append]
      rw [sameMem, Equal.ARM64.getCount, n] at secondBound
      change (Equal.ARM64.traceAt (destination load) mid).length = 7 * (count s).toNat + 11 at secondBound
      simp [prefixTrace, boundTrace, lengths, takeTailTrace, secondBound]
      omega
    · refine ⟨fun no => (no compare).elim, fun _ => ⟨_, _, mid, firstRun, ready, secondRun, ?_⟩⟩
      simp only [publicTrace, if_pos compare, sameTrace, List.append_assoc]
  · rw [if_neg compare] at prefixes
    obtain ⟨t, run, ret, live, zero, written, frame⟩ := prefixes
    have mismatch : ¬ ((count s).toNat = (extent s).toNat ∧
        (count s).toNat ≤ CidPut.wireLimit) :=
      fun h => compare ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩
    refine ⟨t, ?_, ret.trans admitted.continuation, live, zero, ?_, frame, ?_, ?_⟩
    · simpa [publicTrace, compare] using Invocation.direct (callee := destination load) run
    · simpa [visibleMemory, referenceMismatch mismatch] using written
    · by_cases lengths : count s = extent s <;>
        simp [publicTrace, compare, lengths, prefixTrace, boundTrace, returnTrace] <;> omega
    · refine ⟨fun _ => ⟨_, run, ?_⟩, fun yes => (compare yes).elim⟩
      simp only [publicTrace, if_neg compare]

private theorem checkedCall (os : OS) : CallExpected os := by
  intro load s admitted
  obtain ⟨t, run, pc, live, status, mem, frame, len, _⟩ := checkedTransfer os load s admitted
  exact ⟨t, run, pc, live, status, mem, frame, len⟩

theorem linuxCall : LinuxExpected := checkedCall .linux
theorem windowsCall : WindowsExpected := checkedCall .windows
theorem macosCall : MacosExpected := checkedCall .macos

end Quic.CidIs.ARM64
