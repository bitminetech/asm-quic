import Expected.QuicDerNextARM64Aligned
import Proofs.QuicDerNextARM64
import Proofs.QuicDerNextAligned

set_option linter.unusedSimpArgs false

namespace Quic.DerNext.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

private def loadOffset : Instr := .ldr .W64 .X64 false .x9 (.Offset .x1 8)
private def applyOffset : Instr := .addSubShift .W64 .ADD .x0 .x0 .x9 .LSL 0

private def midway (s : State) : State :=
  (s.writeReg64 .x9 (offsetWord s)).setPC (address s.pc 4)

private theorem fetched (i : Fin prefixWords.length)
    (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.mem (site l.actualEntry i.val) =
      decode prefixWords[i.val] := by
  obtain ⟨align, exec, word⟩ := h.image i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, align, exec, Bool.not_true, word]
  rfl

private theorem firstFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem s.mem s.pc = some loadOffset := by
  have pc : site l.actualEntry 0 = s.pc := by simp [site, address, h.pc]
  exact (congrArg ((prefixProgram l.actualEntry).fetchMem s.mem) pc).symm.trans
    ((fetched ⟨0, by decide⟩ h).trans (by decide +kernel))

private theorem secondFetch (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).fetchMem (midway s).mem (midway s).pc = some applyOffset := by
  change (prefixProgram l.actualEntry).fetchMem s.mem (address s.pc 4) = _
  rw [h.pc]
  change (prefixProgram l.actualEntry).fetchMem s.mem (site l.actualEntry 1) = _
  rw [fetched ⟨1, by decide⟩ h]
  decide +kernel

private theorem firstStep (h : AlignedLoaded os l s) :
    (prefixProgram l.actualEntry).evalInst loadOffset s = midway s := by
  have readable : s.mem.canRead (s.regs.read 1#5 + 8) 8 = true := h.offsetRead
  simp [loadOffset, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg64,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC,
    midway, offsetWord, count, address, Reg.x1, Reg.x9]
  intro denied
  exact Bool.noConfusion (readable.symm.trans denied)

private theorem addValue (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem secondStep (l : Load p) (s : State) :
    (prefixProgram l.actualEntry).evalInst applyOffset (midway s) = afterPrefix s := by
  simp [applyOffset, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    State.readReg64, State.readReg, State.setPC, State.writeReg64,
    State.writeReg, State.advancePC, RegFile.read, RegFile.write, midway, afterPrefix,
    shiftVal, shift64, address, input, Reg.x0, Reg.x9, BitVec.add_assoc, addValue]

private theorem prefixTrace (h : AlignedLoaded os l s) :
    alignedHead os.profile (alignedKey (os := os) l s) = [observe loadOffset s, observe applyOffset (midway s)] := by
  cases os <;>
    simp [alignedHead, prefixSites, OS.profile, observe, loadOffset, applyOffset, alignedKey, key, h.pc,
      midway, afterPrefix, evalAddrMode, State.setPC, State.writeReg64, State.writeReg,
      State.readReg64, RegFile.read, RegFile.write, address, count, Reg.x1, Reg.x0, Reg.x9,
      readAt, event]

private theorem projected (os : OS) (l sub : Load os.profile) (s : State)
    (entry : sub.actualEntry = address l.actualEntry 8) (call : sub.actualCall = l.actualCall) :
    key (os := os) sub (afterPrefix s) = suffixKey os.profile (alignedKey (os := os) l s) := by
  cases os <;> simp [key, alignedKey, suffixKey, prefixSize, OS.profile, entry, callReturn, call]

private theorem frameTransfer (s t : State) (h : Frame (afterPrefix s) t) : AlignedFrame s t := by
  refine ⟨?_, ?_⟩
  · intro i x0 x3 x4 x5 x6 x7 x9
    rw [h.1 i x0 x3 x4 x5 x6 x7]
    simp [afterPrefix, State.setPC, State.writeReg64, State.writeReg,
      RegFile.read, RegFile.write, Reg.x0, Reg.x9, x0, x9, Ne.symm x0, Ne.symm x9]
  · have frame := h.2
    cases s
    cases t
    simp_all [afterPrefix, State.writeReg64, State.writeReg, State.setPC, Reg.x0, Reg.x9]

private theorem baseline (os : OS) : Equal (requirements (alignedModel os)) := by
  have old : Equal (requirements (registered os)) := by
    cases os
    · exact linux_equal
    · exact windows_equal
    · exact macos_equal
  unfold alignedModel
  refine alignedEqual old rfl _ _ _ _ _ ?_ ?_ ?_
  · intro l s h
    obtain ⟨n, g, _⟩ := h.geometry
    exact ⟨input s, offsetWord s, n, g⟩
  · intro l s h
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨n, g, _⟩ := h.geometry
    have away (i : Nat) (fit : i < 168) : address l.actualEntry i ≠ callReturn l :=
      prefixAway g i (by cases os <;> exact fit)
    have firstAway : s.pc ≠ callReturn l := by simpa [h.pc, address] using away 0 (by decide)
    have secondPC : (midway s).pc = address l.actualEntry 4 := by simp [midway, State.setPC, h.pc]
    have ret : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix s, loaded, projected os l sub s pc call, ?_⟩
    intro tail t r
    change AlignedRun (os := os) l s (alignedHead os.profile (alignedKey (os := os) l s) ++ tail) t
    refine ⟨loadOffset, applyOffset, midway s, afterPrefix s, tail,
      h.pc, firstAway, loaded.live, firstFetch h, (firstStep h).symm,
      secondPC, secondPC ▸ away 4 (by decide), loaded.live, secondFetch h, (secondStep l s).symm,
      ?_, ?_, ?_, ?_⟩
    · rw [← pc]
      exact r.1
    · rw [← ret]
      exact r.2.1
    · rw [← ret]
      exact r.2.2
    · rw [prefixTrace h]
      rfl
  · intro l s events t h r
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨i, j, middle, mid, tail, _, _, _, f, u, _, _, _, f', u', run, ret, early, traceEq⟩ := r
    cases Option.some.inj ((firstFetch h).symm.trans f)
    rw [firstStep h] at u
    subst middle
    cases Option.some.inj ((secondFetch h).symm.trans f')
    rw [secondStep] at u'
    subst mid
    have resume : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix s, tail, loaded, projected os l sub s pc call,
      ⟨by rw [pc]; exact run, by rw [resume]; exact ret, by rw [resume]; exact early⟩,
      ?_, rfl, id, ?_⟩
    · rw [prefixTrace h]
      exact traceEq
    · rintro ⟨_, live, frame⟩
      exact ⟨ret, live, frameTransfer s t frame⟩

theorem linux_aligned_equal : LinuxAlignedExpected := baseline .linux
theorem windows_aligned_equal : WindowsAlignedExpected := baseline .windows
theorem macos_aligned_equal : MacosAlignedExpected := baseline .macos

/-- The caller needs the concrete state and the exact nested trace at the aligned
entry, including the descriptor offset load. -/
theorem alignedExec (os : OS) (l : Load os.profile) (s : State) (h : AlignedLoaded os l s) :
    let k := alignedKey (os := os) l s
    ∃ t, AlignedRun (os := os) l s ((alignedModel os).trace k) t ∧
      t.pc = callReturn l ∧ input t = (results k).1 ∧ t.status = .Running ∧
      AlignedFrame s t ∧ t.mem = specMemory k s.mem := by
  dsimp only
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨n, g, _⟩ := h.geometry
  have away (i : Nat) (fit : i < 168) : address l.actualEntry i ≠ callReturn l :=
    prefixAway g i (by cases os <;> exact fit)
  have firstAway : s.pc ≠ callReturn l := by simpa [h.pc, address] using away 0 (by decide)
  have secondPC : (midway s).pc = address l.actualEntry 4 := by simp [midway, State.setPC, h.pc]
  have ret : callReturn sub = callReturn l := by simp [callReturn, call]
  obtain ⟨t,r,status,live,frame,mem⟩ := modelExec os sub (afterPrefix s) loaded
  have keyEq := projected os l sub s pc call
  rw [keyEq] at status mem
  refine ⟨t,?_,r.2.1.trans ret,status,live,frameTransfer s t frame,mem⟩
  let tail := trace (key (os := os) sub (afterPrefix s))
  change AlignedRun (os := os) l s
    (alignedHead os.profile (alignedKey (os := os) l s) ++
      trace (suffixKey os.profile (alignedKey (os := os) l s))) t
  rw [← keyEq]
  refine ⟨loadOffset, applyOffset, midway s, afterPrefix s, tail,
    h.pc, firstAway, loaded.live, firstFetch h, (firstStep h).symm,
    secondPC, secondPC ▸ away 4 (by decide), loaded.live, secondFetch h, (secondStep l s).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [← pc]
    exact r.1
  · rw [← ret]
    exact r.2.1
  · rw [← ret]
    exact r.2.2
  · rw [prefixTrace h]
    rfl

theorem alignedUnique {os : OS} {l : Load os.profile} {s t u : State} {es fs}
    (h : AlignedLoaded os l s) (r : AlignedRun (os := os) l s es t)
    (other : AlignedRun (os := os) l s fs u) : t = u := by
  obtain ⟨i, j, middle, mid, tail, _, _, _, f, u, _, _, _, f', u', run, ret, early, traceEq⟩ := r
  cases Option.some.inj ((firstFetch h).symm.trans f)
  rw [firstStep h] at u
  subst middle
  cases Option.some.inj ((secondFetch h).symm.trans f')
  rw [secondStep] at u'
  subst mid
  obtain ⟨i',j',middle',mid',tail',_,_,_,f1,u1,_,_,_,f2,u2,run',ret',early',_⟩ := other
  cases Option.some.inj ((firstFetch h).symm.trans f1)
  rw [firstStep h] at u1
  subst middle'
  cases Option.some.inj ((secondFetch h).symm.trans f2)
  rw [secondStep] at u2
  subst mid'
  exact (uniqueReturn run run' ret ret' early early').1

end Quic.DerNext.ARM64
