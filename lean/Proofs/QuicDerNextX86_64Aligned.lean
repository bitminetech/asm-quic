import Expected.QuicDerNextX86_64Aligned
import Proofs.QuicDerNextX86_64
import Proofs.QuicDerNextAligned

set_option linter.unusedSimpArgs false

namespace Quic.DerNext.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

private theorem fetched (h : AlignedLoaded os l s) :
    prefixFetch s = some prefixInstruction := by
  unfold prefixFetch
  rw [h.pc, if_pos]
  change [UInt8.ofBitVec (s.mem.read (address l.actualEntry 0)),
    UInt8.ofBitVec (s.mem.read (address l.actualEntry 1)),
    UInt8.ofBitVec (s.mem.read (address l.actualEntry 2)),
    UInt8.ofBitVec (s.mem.read (address l.actualEntry 3))] = prefixImage
  rw [(h.image 0 (by decide)).1, (h.image 1 (by decide)).1,
    (h.image 2 (by decide)).1, (h.image 3 (by decide)).1]
  rfl

private theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem stepped (s : Cpu) (live : s.ms = none) : step prefixInstruction s = afterPrefix s := by
  simp [prefixInstruction, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Cpu.getReg, Regs.get, Regs.set, Value.trunc, Size.mask, qMask,
    Value.writeView, Flags.addResult, Ea.offset, Cpu.readMem, address, offsetWord, afterPrefix]

private theorem prefixTrace (h : AlignedLoaded os l s) :
    alignedHead os.profile (alignedKey (os := os) l s) = [prefixObserve s prefixInstruction] := by
  cases os <;>
    simp [alignedHead, prefixSites, OS.profile, alignedKey, key, prefixObserve, prefixInstruction,
      Ea.offset, address, afterPrefix, readAt, event, h.pc, Regs.get]

private theorem projected (os : OS) (l sub : Load os.profile) (s : Cpu)
    (entry : sub.actualEntry = address l.actualEntry 4) (call : sub.actualCall = l.actualCall) :
    key (os := os) sub (afterPrefix s) = suffixKey os.profile (alignedKey (os := os) l s) := by
  cases os <;> simp [key, alignedKey, suffixKey, prefixSize, OS.profile, entry, callReturn, call]

private theorem frameTransfer (s t : Cpu) (h : Frame (afterPrefix s) t) : AlignedFrame s t := by
  refine ⟨?_, h.2.1, h.2.2.1, ?_⟩
  · intro r rdi rax rcx r8 r9 r10 r11 rsp
    rw [h.1 r rax rcx r8 r9 r10 r11 rsp]
    cases r <;> simp_all [afterPrefix, Regs.get]
  · have frame := h.2.2.2
    cases s
    cases t
    simp_all [afterPrefix]

private theorem baseline (os : OS) : Equal (requirements (alignedModel os)) := by
  have old : Equal (requirements (registered os)) := by
    cases os
    · exact linux_equal
    · exact windows_equal
    · exact macos_equal
  unfold alignedModel
  refine alignedEqual old rfl _ _ _ _ _ ?_ ?_ ?_
  · intro l s h
    obtain ⟨n, g, _, _⟩ := h.geometry
    exact ⟨s.regs.rdi, offsetWord s, n, g⟩
  · intro l s h
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨n, g, _, _⟩ := h.geometry
    have away : s.rip ≠ callReturn l := by
      simpa [alignedKey, key, h.pc, address] using prefixAway g 0
        (by cases os <;> decide)
    have ret : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix s, loaded, projected os l sub s pc call, ?_⟩
    intro tail t r
    change AlignedRun (os := os) l s (alignedHead os.profile (alignedKey (os := os) l s) ++ tail) t
    refine ⟨prefixInstruction, afterPrefix s, tail, h.pc, away, loaded.live, fetched h,
      (stepped s loaded.live).symm, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨i, mid, tail, _, _, live, fetch, update, exec, ret, early, traceEq⟩ := r
    have code := Option.some.inj ((fetched h).symm.trans fetch)
    subst i
    rw [stepped s live] at update
    subst mid
    have resume : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix s, tail, loaded, projected os l sub s pc call,
      ⟨by rw [pc]; exact exec, by rw [resume]; exact ret, by rw [resume]; exact early⟩, ?_, rfl, id, ?_⟩
    · rw [prefixTrace h]
      exact traceEq
    · rintro ⟨_, live, sp, frame⟩
      exact ⟨ret, live, sp, frameTransfer s t frame⟩

theorem linux_aligned_equal : LinuxAlignedExpected := baseline .linux
theorem windows_aligned_equal : WindowsAlignedExpected := baseline .windows
theorem macos_aligned_equal : MacosAlignedExpected := baseline .macos

/-- The caller needs the concrete state and the exact nested trace at the aligned
entry, including the descriptor offset load. -/
theorem alignedExec (os : OS) (l : Load os.profile) (s : Cpu) (h : AlignedLoaded os l s) :
    let k := alignedKey (os := os) l s
    ∃ t, AlignedRun (os := os) l s ((alignedModel os).trace k) t ∧
      t.rip = callReturn l ∧ t.regs.rax = (results k).1 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      AlignedFrame s t ∧ t.mem = specMemory k s.mem := by
  dsimp only
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨n, g, _, _⟩ := h.geometry
  have away : s.rip ≠ callReturn l := by
    simpa [alignedKey, key, h.pc, address] using prefixAway g 0
      (by cases os <;> decide)
  have ret : callReturn sub = callReturn l := by simp [callReturn, call]
  obtain ⟨t,r,status,live,sp,frame,mem⟩ := modelExec os sub (afterPrefix s) loaded
  have keyEq := projected os l sub s pc call
  rw [keyEq] at status mem
  refine ⟨t,?_,r.2.1.trans ret,status,live,sp,frameTransfer s t frame,mem⟩
  let tail := trace (key (os := os) sub (afterPrefix s))
  change AlignedRun (os := os) l s
    (alignedHead os.profile (alignedKey (os := os) l s) ++
      trace (suffixKey os.profile (alignedKey (os := os) l s))) t
  rw [← keyEq]
  refine ⟨prefixInstruction, afterPrefix s, tail, h.pc, away, loaded.live, fetched h,
    (stepped s loaded.live).symm, ?_, ?_, ?_, ?_⟩
  · rw [← pc]
    exact r.1
  · rw [← ret]
    exact r.2.1
  · rw [← ret]
    exact r.2.2
  · rw [prefixTrace h]
    rfl

theorem alignedUnique {os : OS} {l : Load os.profile} {s t u : Cpu} {es fs}
    (h : AlignedLoaded os l s) (r : AlignedRun (os := os) l s es t)
    (other : AlignedRun (os := os) l s fs u) : t = u := by
  obtain ⟨i, mid, tail, _, _, live, fetch, update, exec, ret, early, traceEq⟩ := r
  have code := Option.some.inj ((fetched h).symm.trans fetch)
  subst i
  rw [stepped s live] at update
  subst mid
  obtain ⟨i',mid',tail',_,_,live',f1,u1,run',ret',early',_⟩ := other
  have code' := Option.some.inj ((fetched h).symm.trans f1)
  subst i'
  rw [stepped s live'] at u1
  subst mid'
  exact (uniqueReturn exec run' ret ret' early early').1

end Quic.DerNext.X86_64
