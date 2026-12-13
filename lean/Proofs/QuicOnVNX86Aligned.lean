import Expected.QuicOnVNX86Aligned
import Proofs.QuicOnVNX86
import Proofs.QuicOnVNAligned

namespace Quic.OnVN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

private def headTrace (k : Public) : List Observation :=
  [⟨⟨.fetch, k.entry, 4⟩, some (atOffset k.extent 8, 8), none⟩]

private theorem decoded (h : AlignedLoaded os l s) : prefixFetch s.cpu = some prefixInstruction := by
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

private theorem normalized (s : State) (live : s.cpu.ms = none) :
    {s with cpu := X86.step prefixInstruction s.cpu} = afterPrefix s := by
  simp [prefixInstruction, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Cpu.getReg, Regs.get, Regs.set, Value.trunc, Size.mask, qMask,
    Value.writeView, Flags.addResult, Ea.offset, Cpu.readMem, atOffset, offsetWord, afterPrefix]

private theorem observed (h : AlignedLoaded os l s) :
    [prefixObserve s.cpu prefixInstruction] = headTrace (alignedKey l s) := by
  simp [headTrace, prefixObserve, prefixInstruction, h.pc, alignedKey, key,
    afterPrefix, Ea.offset, atOffset, Regs.get]

private theorem prefixFrame (s : State) : frame s (afterPrefix s) := by
  cases s
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem composePrefix (os : OS) (l : Load os.profile) (s : State)
    (h : AlignedLoaded os l s) :
    ∃ sub mid, (machine os).entry sub mid ∧
      ∀ trace t, (machine os).run sub mid trace t →
        AlignedSteps l s (headTrace (alignedKey l s) ++ trace) t := by
  obtain ⟨sub, pc, call, body⟩ := h.body
  obtain ⟨_, geometry, _⟩ := h.geometry
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  have away : s.cpu.rip ≠ returnAddress l := by
    have exclude := prefixAway geometry 0 (by cases os <;> change 0 < 151 <;> decide)
    simpa [alignedKey, key, atOffset, h.pc] using exclude
  refine ⟨sub, afterPrefix s, body, ?_⟩
  intro tail t run
  refine ⟨prefixInstruction, afterPrefix s, tail, h.pc, away, body.live, decoded h, ?_,
    (normalized s body.live).symm, ?_, ?_⟩
  · intro j hj
    rw [h.pc]
    exact (h.image j hj).2.1
  · rw [← pc, ← resume]
    exact run
  · rw [← observed h]
    rfl

private theorem splitPrefix (os : OS) (l : Load os.profile) (s : State)
    (trace : List Observation) (t : State) (h : AlignedLoaded os l s) (r : AlignedSteps l s trace t) :
    ∃ sub mid tail, (machine os).entry sub mid ∧ (machine os).run sub mid tail t ∧
      trace = headTrace (alignedKey l s) ++ tail ∧
      key sub mid = {(alignedKey l s) with entry := atOffset (alignedKey l s).entry (prefixLength os.profile)} ∧
      mid.cpu.mem = s.cpu.mem ∧
      (machine os).expectedMemory sub mid = applyWrites s
        (referenceWrites (alignedKey l s).bytes
          (readConnection (s.cpu.mem.readSize .q) (alignedKey l s).conn)) ∧
      ((machine os).returned sub mid t → (machine os).returned l s t) := by
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨i, mid, tail, _, _, live, fetch, _, update, run, rfl⟩ := r
  cases Option.some.inj ((decoded h).symm.trans fetch)
  rw [normalized s live] at update
  subst mid
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  refine ⟨sub, afterPrefix s, tail, loaded, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change Steps sub.actualEntry (returnAddress sub) (afterPrefix s) tail t
    rwa [pc, resume]
  · rw [← observed h]
    rfl
  · have size : prefixLength os.profile = 4 := by cases os <;> rfl
    simp only [alignedKey, key, pc, resume, size]
  · rfl
  · rintro ⟨rip, rsp, running, fr⟩
    exact ⟨rip.trans resume, rsp, running, frameTrans (prefixFrame s) fr⟩

private theorem baseline (os : OS) : Baseline.Equal ((alignedMachine os).AlignedRequirements alignedInput) := by
  have old : Baseline.Equal (machine os).Requirements := by
    cases os
    · exact linux_equal
    · exact macos_equal
    · exact windows_equal
  refine alignedEqual old prefixImage (AlignedLoaded os) alignedKey AlignedSteps alignedInput
    headTrace ?_ ?_ (by intro k; change 1 ≤ 2; decide) (composePrefix os) (splitPrefix os)
  · intro l s h
    obtain ⟨n, g, _, loan⟩ := h.geometry
    exact ⟨n, g, loan⟩
  · intro l s h e found
    obtain ⟨n, g, _, _⟩ := h.geometry
    simp only [headTrace, List.mem_singleton] at found
    subst e
    simpa [atOffset] using prefixSafe g 0 4 (by decide) (by cases os <;> change 4 ≤ 151 <;> decide) true

theorem linux_aligned_equal : LinuxAlignedEqual := baseline .linux
theorem macos_aligned_equal : MacosAlignedEqual := baseline .macos
theorem windows_aligned_equal : WindowsAlignedEqual := baseline .windows

end Quic.OnVN.X86_64
