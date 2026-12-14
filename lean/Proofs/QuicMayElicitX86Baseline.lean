import Expected.QuicMayElicitX86Baseline
import Proofs.QuicMayElicitContract
import Proofs.QuicMayElicitX86Execution

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract
open Quic.RingFree.X86_64 (OS roundtrip_writeN_in)
open Quic.MayElicit.Contract

private theorem baseline (os : OS) (exec : ExecutionExpected os) (trace : TraceExpected os) :
    Baseline.Equal (machine os).Requirements := by
  apply equal_from_execution
  · intro a h
    change Invocation os at a
    obtain ⟨c, r, u, t, f1, nested, f2, f3, f4, ok, mem, sp, status, pc, kept⟩ :=
      exec a.load a.base a.grants a.cpu h.1
    have observations := (trace a.load a.base a.grants a.cpu h.1 c r u f1 f2 f3).2
    refine ⟨?_, t, ?_, congrArg some status, ⟨ok, sp, pc, kept⟩, mem, ?_⟩
    · intro other first
      cases Option.some.inj (first.symm.trans f1)
      exact nested
    · exact ⟨c, r, u, f1, f2, f3, f4, observations.symm⟩
    · intro i hi
      change some (t.mem.read (a.cpu.regs.r8 + BitVec.ofNat 64 i)) = _
      rw [mem]
      exact congrArg some (roundtrip_writeN_in (afterRing a.cpu) 8 a.cpu.regs.r8
        (decisionWord (entryInput a.cpu)).toBitVec i hi (by decide))
  · intro a left right t u _ first second
    obtain ⟨c, r, v, f1, f2, f3, f4, h⟩ := first
    obtain ⟨c', r', v', g1, g2, g3, g4, k⟩ := second
    cases Option.some.inj (f1.symm.trans g1)
    cases Option.some.inj (f2.symm.trans g2)
    cases Option.some.inj (f3.symm.trans g3)
    exact ⟨h.trans k.symm, Option.some.inj (f4.symm.trans g4)⟩

theorem linux_equal : LinuxExpected := baseline .linux linux_execution linux_trace
theorem windows_equal : WindowsExpected := baseline .windows windows_execution windows_trace
theorem macos_equal : MacosExpected := baseline .macos macos_execution macos_trace

end Quic.MayElicit.X86Frame
