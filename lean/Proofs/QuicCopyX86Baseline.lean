import Expected.QuicCopyX86Baseline
import Proofs.QuicCopyX86_64
import Proofs.QuicCopyBaseline

set_option maxHeartbeats 1600000

namespace Quic.Copy.X86_64
open X86 Quic.Copy.Registered
open Quic.Put24.Contract (Load)

private theorem codeLength (os : OS) : imageSize os.profile = 11 := by cases os <;> rfl
private theorem stackLength (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

private theorem codeBound (os : OS) (p : Public) (geom : EntryGeometry os.profile p)
    (offset : Nat) (small : offset < 11) :
    (region p.entry (imageSize os.profile)).Contains (address p.entry offset) := by
  have valid : (region p.entry (imageSize os.profile)).Valid := by
    cases os <;> exact geom.codeValid
  exact containsAddress _ _ valid (by simpa [region, codeLength] using small)

private theorem traceFacts (os : OS) (p : Public) (geom : EntryGeometry os.profile p) :
    ∀ e ∈ traceAt p,
      (region p.entry (imageSize os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry := by
  intro e member
  unfold traceAt expectedTrace transfers transfer registeredAccess at member
  simp only [List.map_cons, List.map_append, List.map_map, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at member
  rcases member with (rfl | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl | impossible)
  · exact ⟨by simpa [address] using codeBound os p geom 0 (by decide), .inr (.inl (permitsBase _ _)), trivial, by simp [ordinary]⟩
  · simp only [Function.comp_apply, Nat.zero_add, Option.map_some, AllowsRead, AllowsWrite]
    exact ⟨codeBound os p geom 3 (by decide),
      .inl (withinAddress _ i 1 geom.srcValid (by change i + 1 ≤ p.count; omega) (by exact hi)),
      withinAddress _ i 1 geom.dstValid (by change i + 1 ≤ p.count; omega) (by exact hi),
      by simp [ordinary]⟩
  · exact ⟨codeBound os p geom 3 (by decide), trivial, trivial, by simp [ordinary]⟩
  · exact ⟨codeBound os p geom 5 (by decide), trivial, trivial, by simp [ordinary]⟩
  · refine ⟨codeBound os p geom 10 (by decide), .inr (.inr ?_), trivial, by simp [ordinary]⟩
    rw [stackLength]
    exact permitsBase _ _
  · simp at impossible

private theorem traceLength (p : Public) : (traceAt p).length = p.count + 4 := by
  simp [traceAt, expectedTrace, transfers]

private theorem provenRun (os : OS) (load : Load os.profile) (s : Sigma (Loaded os))
    (ready : (registered os).entry load s) :
    ∃ out, (registered os).run load s (traceAt (key s.2)) out ∧
      out.regs.rax = 0 ∧ Copied s.2.cpu.mem.read out.mem.read (key s.2).dst (key s.2).src (key s.2).count ∧
      (registered os).abi load s out ∧ (registered os).frame load s out := by
  rcases s with ⟨stored, input⟩
  obtain ⟨same, _, ret⟩ := ready
  change stored = load at same
  subst stored
  let s : Sigma (Loaded os) := ⟨load, input⟩
  obtain ⟨out, exec, returns, running, registers, env, copied⟩ := call s.1.actualEntry s.2.cpu s.2.entry
  refine ⟨out, ⟨rfl, exec⟩, ?_, copied, ?_, env, registers⟩
  · rw [registers]
  · exact ⟨returns.trans ret, running, by rw [registers]⟩

private theorem allRuns (os : OS) (load : Load os.profile) (s : Sigma (Loaded os)) (out : Cpu)
    (ready : (registered os).entry load s) (run : (registered os).run load s (traceAt (key s.2)) out) :
    out.regs.rax = 0 ∧ Copied s.2.cpu.mem.read out.mem.read (key s.2).dst (key s.2).src (key s.2).count ∧
      (registered os).abi load s out ∧ (registered os).frame load s out := by
  obtain ⟨known, proof, correct⟩ := provenRun os load s ready
  have eq := (determinate _ _ _ _ _ _ proof.2 run.2 rfl).2
  simpa only [eq] using correct

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s t ready run
    exact (allRuns os l s t ready run).1
  · intro l s t ready run
    exact (allRuns os l s t ready run).2.1
  · intro l s t ready run
    exact (allRuns os l s t ready run).2.2
  · refine ⟨?_, ?_⟩
    · intro l s ready
      obtain ⟨out, exec, _⟩ := provenRun os l s ready
      exact ⟨out, exec⟩
    · intro l s _
      exact Nat.le_of_eq (traceLength (key s.2))
  · intro l s ready e member
    obtain ⟨same, geom, _⟩ := ready
    cases same
    obtain ⟨pc, read, write, _⟩ := traceFacts os (key s.2) geom e member
    exact ⟨pc, read, write⟩
  · intro l s ready
    obtain ⟨same, geom, _⟩ := ready
    cases same
    exact ordinaryActions _ _ fun e member => (traceFacts os (key s.2) geom e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

/-- Interface for live callers that supply the registered copy entry. -/
theorem callerRun (os : OS) (load : Load os.profile) (s : Sigma (Loaded os))
    (ready : (registered os).entry load s) :
    ∃ out, (registered os).run load s (traceAt (key s.2)) out ∧
      out.regs.rax = 0 ∧ Copied s.2.cpu.mem.read out.mem.read (key s.2).dst (key s.2).src (key s.2).count ∧
      (registered os).abi load s out ∧ (registered os).frame load s out :=
  provenRun os load s ready

theorem callerTrace (os : OS) (p : Public) (geom : EntryGeometry os.profile p) :
    ∀ e ∈ traceAt p,
      (region p.entry (imageSize os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry :=
  traceFacts os p geom

theorem callerLength (p : Public) : (traceAt p).length = p.count + 4 :=
  traceLength p

end Quic.Copy.X86_64
