import Expected.QuicTlsAppendARM64Aligned
import Proofs.QuicTlsAppendARM64Equal
import Proofs.QuicTlsAppendAligned

set_option linter.unusedSimpArgs false

namespace Quic.TlsAppend.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

private def loadOffset : Instr := .ldr .W64 .X64 false (g 3) (.Offset (g 2) 8)
private def applyOffset : Instr := .addSubShift .W64 .ADD (g 1) (g 1) (g 3) .LSL 0

private theorem fetched (i : Fin prefixWords.length)
    (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.cpu.mem (site l.actualEntry i.val) =
      decode prefixWords[i.val] := by
  obtain ⟨align, exec, word⟩ := h.image i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, align, exec, Bool.not_true, word]
  rfl

private theorem firstFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.cpu.mem s.cpu.pc = some loadOffset := by
  have pc : site l.actualEntry 0 = s.cpu.pc := by simp [site, atOffset, h.pc]
  exact (congrArg ((prefixProgram l.actualEntry).fetchMem s.cpu.mem) pc).symm.trans
    ((fetched ⟨0, by decide⟩ h).trans (by decide +kernel))

private theorem secondFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem (midway s).mem (midway s).pc = some applyOffset := by
  change (prefixProgram l.actualEntry).fetchMem s.cpu.mem (atOffset s.cpu.pc 4) = _
  rw [h.pc]
  change (prefixProgram l.actualEntry).fetchMem s.cpu.mem (site l.actualEntry 1) = _
  rw [fetched ⟨1, by decide⟩ h]
  decide +kernel

private theorem firstStep (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).evalInst loadOffset s.cpu = midway s := by
  have readable : s.cpu.mem.canRead (s.cpu.regs.read 2#5 + 8) 8 = true := h.offsetRead
  simp [loadOffset, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg64,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, midway, offsetWord, atOffset,
    readable]
  intro denied
  exact Bool.noConfusion (readable.symm.trans denied)

private theorem addValue (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem secondStep (l : Load p) (s : State) :
    (prefixProgram l.actualEntry).evalInst applyOffset (midway s) = (afterPrefix s).cpu := by
  simp [applyOffset, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    State.readReg64, State.readReg, State.setPC, State.writeReg64,
    State.writeReg, State.advancePC, RegFile.read, RegFile.write, midway, afterPrefix,
    shiftVal, shift64, atOffset, BitVec.add_assoc, addValue]

private theorem observed (h : AlignedLoaded os l s) :
    prefixTrace os.profile (alignedKey (os := os) l s) =
      [observe loadOffset s.cpu, observe applyOffset (midway s)] := by
  cases os <;>
    simp [prefixTrace, prefixSites, prefixSize, OS.profile, observe, loadOffset, applyOffset,
      alignedKey, key, h.pc, midway, afterPrefix, evalAddrMode, State.setPC, State.writeReg64,
      State.writeReg, State.readReg64, RegFile.read, RegFile.write, atOffset]

private theorem projected (os : OS) (l sub : Load os.profile) (s : State)
    (entry : sub.actualEntry = atOffset l.actualEntry 8) (call : sub.actualCall = l.actualCall) :
    key sub (afterPrefix s) = suffixKey os.profile (alignedKey (os := os) l s) := by
  cases os <;> simp [key, alignedKey, suffixKey, prefixSize, OS.profile, entry, continuation, call, afterPrefix]

private theorem frameTransfer (s t : State) (h : frame (afterPrefix s) t) : frame s t := by
  obtain ⟨regs, rest, perms, extent, outside⟩ := h
  refine ⟨?_, ?_, perms, extent, outside⟩
  · intro r saved
    have a : r ≠ 1#5 := by intro e; subst r; simp at saved
    have b : r ≠ 3#5 := by intro e; subst r; simp at saved
    rw [regs r saved]
    simp [afterPrefix, midway, State.setPC, State.writeReg64, State.writeReg, RegFile.read,
      RegFile.write, a, b, Ne.symm a, Ne.symm b]
  · cases s
    cases t
    simp_all [afterPrefix, midway, State.writeReg64, State.writeReg, State.setPC]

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
    have away (i : Nat) (hi : i ∈ prefixSites os.profile) : atOffset l.actualEntry i ≠ continuation l :=
      prefixAway h.geometry hi
    have firstAway : s.cpu.pc ≠ continuation l := by
      have hi : 0 ∈ prefixSites os.profile := by cases os <;> decide
      simpa [h.pc, atOffset] using away 0 hi
    have secondAway : atOffset l.actualEntry 4 ≠ continuation l := by
      exact away 4 (by cases os <;> decide)
    have secondPC : (midway s).pc = atOffset l.actualEntry 4 := by simp [midway, State.setPC, h.pc]
    have ret : continuation sub = continuation l := by simp [continuation, call]
    refine ⟨sub, afterPrefix s, loaded, ?_⟩
    intro tail t r
    refine ⟨loadOffset, applyOffset, midway s, (afterPrefix s).cpu, tail,
      h.pc, firstAway, loaded.live, firstFetch h, (firstStep h).symm,
      secondPC, secondPC ▸ secondAway, loaded.live, secondFetch h, (secondStep l s).symm,
      ?_, r.2.1, r.2.2, ?_⟩
    · rw [← pc, ← ret]
      exact r.1
    · rw [observed h]
      rfl
  · intro l s events t h r
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨i, j, middle, mid, tail, _, _, _, f, u, _, _, _, f', u', run, extent, outside, traceEq⟩ := r
    cases Option.some.inj ((firstFetch h).symm.trans f)
    rw [firstStep h] at u
    subst middle
    cases Option.some.inj ((secondFetch h).symm.trans f')
    rw [secondStep] at u'
    subst mid
    have ret : continuation sub = continuation l := by simp [continuation, call]
    have loc : sub.actualEntry = atOffset l.actualEntry (prefixSize os.profile) := by
      cases os <;> exact pc
    refine ⟨sub, afterPrefix s, tail, loc, loaded, projected os l sub s pc call,
      ⟨by rw [pc, ret]; exact run, extent, outside⟩, ?_, rfl, rfl, frameTransfer s t, ?_⟩
    · rw [observed h]
      exact traceEq
    · rintro ⟨returned, live, sp, core⟩
      exact ⟨ret ▸ returned, live, sp, frameTransfer s t core⟩

/-- In addition to permission bits, the caller needs backing for later loads. -/
theorem alignedReadable {os : OS} {l : Load os.profile} {s t : State} {events : List Access}
    (h : AlignedLoaded os l s) (r : AlignedRun (os := os) l s events t) :
    ∀ v n, s.cpu.mem.canRead v n = true → t.cpu.mem.canRead v n = true := by
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨i, j, middle, mid, tail, _, _, _, f, u, _, _, _, f', u', run, extent, outside, traceEq⟩ := r
  cases Option.some.inj ((firstFetch h).symm.trans f)
  rw [firstStep h] at u
  subst middle
  cases Option.some.inj ((secondFetch h).symm.trans f')
  rw [secondStep] at u'
  subst mid
  have ret : continuation sub = continuation l := by simp [continuation, call]
  obtain ⟨u,steps,facts⟩ := Quic.TlsAppend.ARM64.run loaded
  rw [pc,ret] at steps
  have eq := (deterministic steps run).2
  rw [← eq]
  exact facts.readable

theorem linux_aligned_equal : LinuxAlignedExpected := baseline .linux
theorem windows_aligned_equal : WindowsAlignedExpected := baseline .windows
theorem macos_aligned_equal : MacosAlignedExpected := baseline .macos

end Quic.TlsAppend.ARM64
