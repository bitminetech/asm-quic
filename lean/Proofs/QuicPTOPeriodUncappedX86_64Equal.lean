import Expected.QuicPTOPeriodUncappedX86_64Equal
import Proofs.QuicPTOPeriodUncappedLinked
import Proofs.QuicPTOPeriodUncappedX86_64Invalid
import Proofs.QuicPTOPeriodUncappedX86_64Full

namespace Quic.PTOPeriodUncapped.X86_64
open X86

set_option maxRecDepth 4096

private theorem decoderExtends (bs : List UInt8) (i : Instr) (h : decodeInstruction bs = some i) :
    decodeFull bs = some i := by
  unfold decodeInstruction at h
  split at h <;> first | exact h | cases h

private theorem invalidToFull (base : Word) {s t : Cpu} {trace : List Event}
    (h : Fetched base s trace t) : FetchedFull base s trace t := by
  induction h with
  | done => exact .done _
  | next live fetch _ ih => exact .next live (decoderExtends _ _ fetch) ih

theorem equal : CoreExpected := by
  intro base s r w x e io
  by_cases unknown : 2 < (inputs s).space.toNat
  · obtain ⟨t, fetched, mem, norm⟩ := invalid_space_equal base s r w x e unknown
    refine ⟨t, ?_, mem, norm, ?_⟩
    · simpa only [fullTrace, if_pos unknown] using invalidToFull base fetched
    · simp [fullTrace, unknown, invalidTrace]
  · have valid : (inputs s).space.toNat ≤ 2 := by omega
    by_cases variance : (inputs s).variance >>> (62 : Nat) ≠ 0
    · obtain ⟨canonical, grant⟩ := io.1 varianceOffset (by simp)
      obtain ⟨t, fetched, mem, norm, bound⟩ := variance_overflow_equal base s r w x e grant canonical valid variance
      refine ⟨t, ?_, mem, norm, ?_⟩
      · simpa only [fullTrace, if_neg unknown, if_pos variance] using fetched
      · rw [fullTrace, if_neg unknown, if_pos variance, bound]
        decide
    · obtain ⟨t, fetched, mem, norm, bound⟩ :=
        remaining_equal base s r w x e io valid (Classical.not_not.mp variance)
      have trace : fullTrace base s = remainingTrace base s := by
        simp only [fullTrace, if_neg unknown, if_neg variance]
      exact ⟨t, trace.symm ▸ fetched, mem, norm, trace.symm ▸ bound⟩

private theorem linked_equal (p : Linked.Profile) : LinkedExpected p := by
  refine ⟨Linked.load_preserved p, ?_⟩
  intro call s r w x e io returns
  obtain ⟨t, history, mem, norm, steps⟩ := equal call.actualEntry s r w x e io
  exact ⟨t, history, mem, norm, norm.2.2.1.trans returns, steps⟩

theorem linux_equal : LinkedExpected .linuxX86 := linked_equal .linuxX86
theorem macos_equal : LinkedExpected .macosX86 := linked_equal .macosX86
theorem windows_equal : LinkedExpected .windowsX86 := linked_equal .windowsX86

theorem public_trace (base : Word) (s other : Cpu)
    (values : inputs s = inputs other) (conn : s.regs.rdi = other.regs.rdi)
    (space : s.regs.rsi = other.regs.rsi) (out : s.regs.rdx = other.regs.rdx)
    (stack : s.regs.rsp = other.regs.rsp) :
    fullTrace base s = fullTrace base other := by
  simp only [fullTrace, invalidTrace, varianceTrace, remainingTrace, frontTrace, smoothTrace, failureTail,
    smoothSum, delayedSum, delayPrefix, delayedRoute, delayTrace, countTrace, backoffTrace, outputPeriod, successTail,
    values, conn, space, out, stack]

theorem trace_access (base : Word) (s : Cpu) :
    ∀ e ∈ fullTrace base s,
      permittedAccess (arguments s) e ∨ e.2 = (some (s.regs.rsp, 8), none) := by
  unfold fullTrace
  split
  · simp [invalidTrace, permittedAccess, arguments]
  split
  · simp [varianceTrace, permittedAccess, arguments]
  unfold remainingTrace
  split
  · simp [frontTrace, smoothTrace, failureTail, permittedAccess, arguments]
  split
  · simp [frontTrace, smoothTrace, delayPrefix, delayedRoute, failureTail, permittedAccess, arguments]
  unfold delayTrace
  split <;> split <;> (try split) <;>
    simp [frontTrace, smoothTrace, delayPrefix, delayedRoute, countTrace, backoffTrace, failureTail,
      successTail, permittedAccess, arguments]

end Quic.PTOPeriodUncapped.X86_64
