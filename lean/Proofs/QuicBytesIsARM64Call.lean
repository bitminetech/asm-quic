import Expected.QuicBytesIsARM64Baseline
import Proofs.QuicBytesIsARM64
import Proofs.QuicEqualARM64

namespace Quic.BytesIs.ARM64

open Arm64 Quic.Put24.Contract
set_option maxHeartbeats 2000000

theorem measuredJump : decode jumpWord = some (.b jumpDelta) := by decide +kernel

private theorem tailAddress (os : OS) (load : Load os.profile)
    (identity : load.linkedEntry = os.linkedEntries.1) :
    tailPC load.actualEntry jumpDelta = destination load := by
  rw [load.entryIdentity, identity]
  have constant : os.linkedEntries.1 + 32 + jumpDelta = os.linkedEntries.2 := by
    cases os <;> decide +kernel
  unfold tailPC site destination
  change os.linkedEntries.1 + load.slide + 32 + jumpDelta = os.linkedEntries.2 + load.slide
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

structure DirectEntry (start dest ret : Word) (s : State) : Prop extends
    Entry start jumpWord jumpDelta s where
  targetAddress : tailPC start jumpDelta = dest
  continuation : s.readReg64 .lr = ret
  tailImage : Equal.ARM64.HasImage dest s.mem
  firstSpan : ∀ i, i < (count s).toNat →
    s.mem.canRead (Equal.address (s.readReg64 .x0) i) 1 = true
  secondSpan : ∀ i, i < (extent s).toNat →
    s.mem.canRead (Equal.address (s.readReg64 .x2) i) 1 = true
  tailApart : ∀ i, i < 8 → ∀ j, j < 68 →
    Equal.address (s.readReg64 .x4) i ≠ Equal.address dest j

def transferAt (start dest : Word) (s : State) (events : List Equal.Registered.Event) (t : State) : Prop :=
  (count s ≠ extent s → ∃ trace, Executes start jumpWord trace s t ∧ events = trace.map liftEvent) ∧
  (count s = extent s → ∃ headTrace suffix mid,
    Executes start jumpWord headTrace s mid ∧
    Equal.ARM64.Entry dest mid ∧
    Equal.ARM64.Executes dest suffix mid t ∧
    events = (headTrace ++ suffix).map liftEvent)

theorem directTransfer (start dest continuation : Word) (s : State) (admitted : DirectEntry start dest continuation s) :
    ∃ t, Invocation start dest (publicTrace start dest s) s t ∧
      t.pc = continuation ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      visibleMemory s t ∧ Equal.ARM64.Frame s t ∧
      (publicTrace start dest s).length ≤ 7 * (count s).toNat + 20 ∧
      transferAt start dest s ((publicTrace start dest s).map liftEvent) t := by
  have prefixes := checkedPrefix start jumpWord jumpDelta s admitted.toEntry
  by_cases lengths : count s = extent s
  · rw [if_pos lengths] at prefixes
    obtain ⟨mid, firstRun, pc, live, sameMem, a, b, n, out, frame⟩ := prefixes
    have target : mid.pc = dest := pc.trans admitted.targetAddress
    have ready : Equal.ARM64.Entry dest mid := by
      refine ⟨target, live, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sameMem]
        exact admitted.tailImage
      · simpa [Equal.ARM64.getCount, sameMem, n] using admitted.firstRead
      · simpa [Equal.ARM64.getCount, Equal.ARM64.getA, sameMem, n, a, count] using admitted.firstSpan
      · intro i h
        simp only [Equal.ARM64.getCount, sameMem, n] at h
        change i < (count s).toNat at h
        rw [lengths] at h
        simpa [Equal.ARM64.getB, sameMem, b] using admitted.secondSpan i h
      · simpa [Equal.ARM64.getOutput, sameMem, out] using admitted.outputWrite
      · simpa [Equal.ARM64.getOutput, out] using admitted.tailApart
    obtain ⟨t, secondRun, secondBound, ret, running, status, _, _, _, written, returned, _⟩ :=
      Equal.ARM64.fetchedCall dest mid ready
    have sameTrace : Equal.ARM64.traceAt dest mid =
        [(dest, some (s.readReg64 .x1, 8), none),
            (Equal.ARM64.site dest 1, none, none)] ++
          Equal.ARM64.loopTrace dest (s.readReg64 .x0) (s.readReg64 .x2)
            (s.readReg64 .x4) (count s).toNat := by
      simp [Equal.ARM64.traceAt, Equal.ARM64.entryTrace, Equal.ARM64.getCount,
        Equal.ARM64.getA, Equal.ARM64.getB, Equal.ARM64.getOutput, sameMem, a, b, n, out, count]
    have equalNat : (count s).toNat = (extent s).toNat := congrArg BitVec.toNat lengths
    refine ⟨t, ?_, ret.trans ((preserveLink frame).trans admitted.continuation),
      running, ?_, ?_, frameTrans frame returned, ?_, ?_⟩
    · unfold publicTrace
      rw [if_pos lengths, ← sameTrace, ← List.append_assoc]
      exact .tail firstRun target secondRun
    · simpa [Equal.ARM64.getA, Equal.reference] using status
    · unfold visibleMemory
      rw [reference, if_pos equalNat]
      simpa [Equal.ARM64.getA, Equal.ARM64.getB, Equal.ARM64.getCount, Equal.ARM64.getOutput,
        sameMem, a, b, n, out, count] using written
    · unfold publicTrace
      rw [if_pos lengths, ← sameTrace, List.length_append, List.length_append]
      rw [sameMem, Equal.ARM64.getCount, n] at secondBound
      change (Equal.ARM64.traceAt dest mid).length = 7 * (count s).toNat + 11 at secondBound
      simp [prefixTrace, takeTailTrace, secondBound]
      omega
    · refine ⟨fun no => (no lengths).elim, fun _ => ⟨_, _, mid, firstRun, ready, secondRun, ?_⟩⟩
      simp only [publicTrace, if_pos lengths, sameTrace, List.append_assoc]
  · rw [if_neg lengths] at prefixes
    obtain ⟨t, run, ret, live, zero, written, frame⟩ := prefixes
    have nats : (count s).toNat ≠ (extent s).toNat := fun h => lengths (BitVec.eq_of_toNat_eq h)
    refine ⟨t, ?_, ret.trans admitted.continuation, live, zero, ?_, frame, ?_, ?_⟩
    · simpa [publicTrace, lengths] using Invocation.direct (callee := dest) run
    · simpa [visibleMemory, reference, nats] using written
    · simp [publicTrace, lengths, prefixTrace, returnTrace]
    · refine ⟨fun _ => ⟨_, run, ?_⟩, fun yes => (lengths yes).elim⟩
      simp only [publicTrace, if_neg lengths]

theorem checkedTransfer (os : OS) (load : Load os.profile) (s : State) (admitted : Admitted os load s) :
    ∃ t, Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
      t.pc = load.actualCall + 4 ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      visibleMemory s t ∧ Equal.ARM64.Frame s t ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 7 * (count s).toNat + 20 ∧
      transfer (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t := by
  exact directTransfer _ _ _ _ ⟨admitted.toEntry,tailAddress os load admitted.linked,admitted.continuation,
    admitted.tailImage,admitted.firstSpan,admitted.secondSpan,admitted.tailApart⟩

private theorem checkedCall (os : OS) : CallExpected os := by
  intro load s admitted
  obtain ⟨t, run, pc, live, status, mem, frame, len, _⟩ := checkedTransfer os load s admitted
  exact ⟨t, run, pc, live, status, mem, frame, len⟩

theorem linuxCall : LinuxExpected := checkedCall .linux
theorem windowsCall : WindowsExpected := checkedCall .windows
theorem macosCall : MacosExpected := checkedCall .macos

end Quic.BytesIs.ARM64
