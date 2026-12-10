import Expected.QuicRecordAtX86Baseline
import Proofs.QuicRecordAtContract
import Proofs.QuicRecordAtX86_64

namespace Quic.RecordAt.X86_64

open X86 Quic.Put24.Contract Registered

private theorem modeled_eq (os : OS) {load : Load os.profile} {s : Cpu}
    (entry : LoadedEntry os load s) :
    modeledTrace s = Registered.trace os.profile ((registered os).publicKey load s) := by
  rw [(accessAndFrame _ _ _ _ _ entry.core).1]
  cases os <;> simp [registered, OS.profile, Registered.trace, expectedTrace]

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    have ram := (exactEffect _ _ _ _ _ entry.core).1
    obtain ⟨status, rsp, ret, live, regs, controls⟩ := callGuarantee _ _ _ _ _ entry.core
    refine ⟨call s, ⟨fetchedSteps s load.actualEntry _ _ _ entry.core, (modeled_eq os entry).symm⟩,
      ⟨ram, (accessAndFrame _ _ _ _ _ entry.core).2, ?_⟩,
      ⟨ret.trans entry.link, rsp, live, regs, controls⟩, congrArg some status⟩
    intro i hi
    change some ((call s).mem.read (s.regs.rdx + BitVec.ofNat 64 i)) =
      some ((referenceValue s >>> (8 * i)).setWidth 8)
    rw [ram]
    exact congrArg some (roundtrip_writeN_in s.mem 8 s.regs.rdx (referenceValue s) i hi (by decide))
  · intro load s left right a b first second
    exact Option.some.inj (first.1.symm.trans second.1)
  · intro load s es t admitted fetched
    obtain ⟨entry⟩ := admitted
    exact fetched.2.trans (modeled_eq os entry)
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    apply Registered.footprint_from_extents
    · cases os <;> exact entry.core.codeExtent
    · exact entry.core.inputExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.RecordAt.X86_64
