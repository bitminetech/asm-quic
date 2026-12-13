import Expected.QuicOnVNARM64Aligned
import Proofs.QuicOnVNARM64
import Proofs.QuicOnVNAligned

namespace Quic.OnVN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

private def loadOffset : Instr := .ldr .W64 .X64 false (g 3) (.Offset (g 2) 8)
private def applyOffset : Instr := .addSubShift .W64 .ADD (g 0) (g 0) (g 3) .LSL 0

private def midway (s : State) : State :=
  (s.writeReg64 (g 3) (offsetWord s)).setPC (atOffset s.pc 4)

private def headTrace (k : Public) : List Observation :=
  [⟨⟨.fetch, k.entry, 4⟩, some (atOffset k.extent 8, 8), none⟩,
   ⟨⟨.fetch, atOffset k.entry 4, 4⟩, none, none⟩]

private theorem fetched (i : Fin prefixWords.length)
    (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.mem (site l.actualEntry i.val) =
      decode prefixWords[i.val] := by
  obtain ⟨align, exec, word⟩ := h.image i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, align, exec, Bool.not_true, word, ne_self_iff_false]

private theorem firstFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.mem s.pc = some loadOffset := by
  have pc : site l.actualEntry 0 = s.pc := by simp [site, atOffset, h.pc]
  exact (congrArg ((prefixProgram l.actualEntry).fetchMem s.mem) pc).symm.trans
    ((fetched ⟨0, by decide⟩ h).trans (by decide +kernel))

private theorem secondFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem (midway s).mem (midway s).pc = some applyOffset := by
  change (prefixProgram l.actualEntry).fetchMem s.mem (atOffset s.pc 4) = _
  rw [h.pc]
  change (prefixProgram l.actualEntry).fetchMem s.mem (site l.actualEntry 1) = _
  rw [fetched ⟨1, by decide⟩ h]
  decide +kernel

private theorem firstStep (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).evalInst loadOffset s = midway s := by
  have readable : s.mem.canRead (s.regs.read 2#5 + 8) 8 = true := h.offsetRead
  simp [loadOffset, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg64,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, g,
    midway, offsetWord, atOffset]
  intro denied
  exact (Bool.noConfusion (readable.symm.trans denied))

private theorem addValue (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem secondStep (l : Load p) (s : State) :
    (prefixProgram l.actualEntry).evalInst applyOffset (midway s) = afterPrefix s := by
  simp [applyOffset, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    State.readReg64, State.readReg, State.setPC, State.writeReg64,
    State.writeReg, State.advancePC, RegFile.read, RegFile.write, midway, afterPrefix,
    shiftVal, shift64, g, atOffset, BitVec.add_assoc, addValue]

private theorem observed (h : AlignedLoaded os l s) :
    [observe loadOffset s, observe applyOffset (midway s)] = headTrace (alignedKey l s) := by
  simp [headTrace, observe, loadOffset, applyOffset, alignedKey, key, h.pc,
    midway, afterPrefix, evalAddrMode, State.setPC, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, g, atOffset]

private theorem prefixFrame (s : State) : frame s (afterPrefix s) :=
  frameTrans (frameReg _ 3 _ (by decide))
    (frameTrans (frameReg _ 0 _ (by decide)) (framePC _ _))

private theorem composePrefix (os : OS) (l : Load os.profile) (s : State)
    (h : AlignedLoaded os l s) :
    ∃ sub mid, (machine os).entry sub mid ∧
      ∀ trace t, (machine os).run sub mid trace t →
        AlignedSteps l s (headTrace (alignedKey l s) ++ trace) t := by
  obtain ⟨sub, pc, call, body⟩ := h.body
  obtain ⟨_, geometry, _⟩ := h.geometry
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  have away (i : Nat) (fit : i < 144) : atOffset l.actualEntry i ≠ returnAddress l :=
    prefixAway geometry i (by cases os <;> exact fit)
  have firstAway : s.pc ≠ returnAddress l := by simpa [h.pc, atOffset] using away 0 (by decide)
  have secondPC : (midway s).pc = atOffset l.actualEntry 4 := by simp [midway, State.setPC, h.pc]
  have live : s.status = .Running := body.live
  refine ⟨sub, afterPrefix s, body, ?_⟩
  intro tail t run
  refine ⟨loadOffset, applyOffset, midway s, afterPrefix s, tail,
    h.pc, firstAway, live, firstFetch h, (firstStep h).symm, secondPC,
    secondPC ▸ away 4 (by decide), live, secondFetch h, (secondStep l s).symm, ?_, ?_⟩
  · rw [← pc, ← resume]
    exact run
  · rw [← observed h]
    rfl

private theorem splitPrefix (os : OS) (l : Load os.profile) (s : State)
    (trace : List Observation) (t : State) (h : AlignedLoaded os l s) (r : AlignedSteps l s trace t) :
    ∃ sub mid tail, (machine os).entry sub mid ∧ (machine os).run sub mid tail t ∧
      trace = headTrace (alignedKey l s) ++ tail ∧
      key sub mid = {(alignedKey l s) with entry := atOffset (alignedKey l s).entry (prefixLength os.profile)} ∧
      mid.mem = s.mem ∧
      (machine os).expectedMemory sub mid = applyWrites s
        (referenceWrites (alignedKey l s).bytes (readConnection s.mem.read64 (alignedKey l s).conn)) ∧
      ((machine os).returned sub mid t → (machine os).returned l s t) := by
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨i, j, a, b, tail, _, _, _, fetch, update, _, _, _, fetch', update', run, rfl⟩ := r
  cases Option.some.inj ((firstFetch h).symm.trans fetch)
  rw [firstStep h] at update
  subst a
  cases Option.some.inj ((secondFetch h).symm.trans fetch')
  rw [secondStep l s] at update'
  subst b
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  refine ⟨sub, afterPrefix s, tail, loaded, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change Steps sub.actualEntry (returnAddress sub) (afterPrefix s) tail t
    rwa [pc, resume]
  · rw [← observed h]
    rfl
  · have size : prefixLength os.profile = 8 := by cases os <;> rfl
    simp only [alignedKey, key, pc, resume, size]
  · rfl
  · rintro ⟨pc, sp, live, fr⟩
    exact ⟨pc.trans resume, sp, live, frameTrans (prefixFrame s) fr⟩

private theorem baseline (os : OS) : Baseline.Equal ((alignedMachine os).AlignedRequirements alignedInput) := by
  have old : Baseline.Equal (machine os).Requirements := by
    cases os
    · exact linux_equal
    · exact macos_equal
    · exact windows_equal
  refine alignedEqual old _ (AlignedLoaded os) alignedKey AlignedSteps alignedInput
    headTrace ?_ ?_ (by intro k; change 2 ≤ 2; decide) (composePrefix os) (splitPrefix os)
  · intro l s h
    obtain ⟨n, g, _, loan⟩ := h.geometry
    exact ⟨n, g, loan⟩
  · intro l s h e found
    obtain ⟨n, g, _, _⟩ := h.geometry
    simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · simpa [atOffset] using prefixSafe g 0 4 (by decide) (by cases os <;> change 4 ≤ 144 <;> decide) true
    · exact prefixSafe g 4 4 (by decide) (by cases os <;> change 8 ≤ 144 <;> decide) false

theorem linux_aligned_equal : LinuxAlignedEqual := baseline .linux
theorem macos_aligned_equal : MacosAlignedEqual := baseline .macos
theorem windows_aligned_equal : WindowsAlignedEqual := baseline .windows

end Quic.OnVN.ARM64
