import Expected.QuicTlsAppendX86_64Aligned
import Proofs.QuicTlsAppendX86_64Equal
import Proofs.QuicTlsAppendAligned

set_option linter.unusedSimpArgs false

namespace Quic.TlsAppend.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

private theorem fetched (h : AlignedLoaded os l s) :
    prefixFetch s = some prefixInstruction := by
  unfold prefixFetch
  rw [h.pc, if_pos]
  change [UInt8.ofBitVec (s.cpu.mem.read (atOffset l.actualEntry 0)),
    UInt8.ofBitVec (s.cpu.mem.read (atOffset l.actualEntry 1)),
    UInt8.ofBitVec (s.cpu.mem.read (atOffset l.actualEntry 2)),
    UInt8.ofBitVec (s.cpu.mem.read (atOffset l.actualEntry 3))] = prefixImage
  rw [(h.image 0 (by decide)).1, (h.image 1 (by decide)).1,
    (h.image 2 (by decide)).1, (h.image 3 (by decide)).1]
  rfl

private theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem stepped (s : State) (live : s.cpu.ms = none) :
    {s with cpu := step prefixInstruction s.cpu} = afterPrefix s := by
  simp [prefixInstruction, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Cpu.getReg, Regs.get, Regs.set, Value.trunc, Size.mask, qMask,
    Value.writeView, Flags.addResult, Ea.offset, Cpu.readMem, atOffset, offsetWord, afterPrefix]

private theorem observed (h : AlignedLoaded os l s) :
    prefixTrace os.profile (alignedKey (os := os) l s) = [prefixObserve s prefixInstruction] := by
  cases os <;>
    simp [prefixTrace, prefixSites, prefixSize, OS.profile, alignedKey, key, prefixObserve,
      prefixInstruction, Ea.offset, atOffset, afterPrefix, h.pc, Regs.get]

private theorem projected (os : OS) (l sub : Load os.profile) (s : State)
    (entry : sub.actualEntry = atOffset l.actualEntry 4) (call : sub.actualCall = l.actualCall) :
    key sub (afterPrefix s) = suffixKey os.profile (alignedKey (os := os) l s) := by
  cases os <;> simp [key, alignedKey, suffixKey, prefixSize, OS.profile, entry, continuation, call, afterPrefix]

private theorem frameTransfer (s t : State) (h : frame (afterPrefix s) t) : frame s t := by
  obtain ⟨cpu, df, metadata⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases s
    cases t
    simp_all [afterPrefix]
  · simpa [afterPrefix, Flags.add] using df
  · cases s
    cases t
    simp_all [afterPrefix]

private theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  have old : Equal (requirements (machine os)) := by
    cases os
    · exact linux_equal
    · exact macos_equal
    · exact windows_equal
  unfold registered
  refine alignedEqual _ _ _ _ _ old rfl rfl (fun _ _ h => ⟨h.geometry, h.borrowed⟩) ?_ ?_
  · intro l s h
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    have away : s.cpu.rip ≠ continuation l := by
      have valid : 0 ∈ prefixSites os.profile := by cases os <;> decide
      simpa [alignedKey, key, h.pc, atOffset] using prefixAway h.geometry valid
    have ret : continuation sub = continuation l := by simp [continuation, call]
    refine ⟨sub, afterPrefix s, loaded, ?_⟩
    intro tail t r
    refine ⟨prefixInstruction, afterPrefix s, tail, h.pc, away, loaded.live, fetched h,
      ?_, (stepped s loaded.live).symm, ?_, ?_⟩
    · intro j hj
      rw [h.pc]
      exact (h.image j hj).2.1
    · rw [← pc, ← ret]
      exact r
    · rw [observed h]
      rfl
  · intro l s events t h r
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨i, mid, tail, _, _, live, fetch, _, update, exec, traceEq⟩ := r
    have code := Option.some.inj ((fetched h).symm.trans fetch)
    subst i
    rw [stepped s live] at update
    subst mid
    have ret : continuation sub = continuation l := by simp [continuation, call]
    have loc : sub.actualEntry = atOffset l.actualEntry (prefixSize os.profile) := by
      cases os <;> exact pc
    refine ⟨sub, afterPrefix s, tail, loc, loaded, projected os l sub s pc call,
      ?_, ?_, rfl, rfl, frameTransfer s t, ?_⟩
    · change Steps sub.actualEntry (continuation sub) (afterPrefix s) tail t
      rw [pc, ret]
      exact exec
    · rw [observed h]
      exact traceEq
    · rintro ⟨returned, live, sp, core⟩
      exact ⟨ret ▸ returned, live, sp, frameTransfer s t core⟩

theorem linux_aligned_equal : LinuxAlignedExpected := baseline .linux
theorem windows_aligned_equal : WindowsAlignedExpected := baseline .windows
theorem macos_aligned_equal : MacosAlignedExpected := baseline .macos

end Quic.TlsAppend.X86_64
