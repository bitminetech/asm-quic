import Expected.QuicPersistentCongestionLinked
import Proofs.QuicPersistentCongestionReference
import Proofs.QuicPersistentCongestionX86_64
import Proofs.QuicPersistentCongestionARM64Execution
import Proofs.QuicPersistentCongestionRISCV64Execution

namespace Quic.PersistentCongestion.Linked

open Quic.Put24.Contract (Profile)

theorem call_target : CallTargetExpected := by
  intro p load displacement
  have decoded : callDisplacement p = BitVec.ofNat 64 (incoming p).distance := by
    cases p <;> decide
  rw [decoded, ← displacement, load.callIdentity, load.entryIdentity,
    ← load.linkedTarget, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm load.slide load.displacement]

private theorem collapses_iff (s : RecoveryState) (h : List Packet) (span : Word)
    (summary : ExactSummary s h span) : s.duration < span.toNat ↔ s.establishes h := by
  rw [summary]
  exact (reference s h).2.1

private theorem x86 (p : Profile) : X86Expected p := by
  intro load s history entry linked retSlot summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := X86_64.executes load.actualEntry s entry
  refine ⟨call_target p load linked.2.2.1, t, trace, fetched, ret, ret.1.trans retSlot, bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (X86_64.before s).establishes history
  · simpa only [if_pos event, X86_64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, X86_64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

private theorem arm (p : Profile) : ARMExpected p := by
  intro load s history entry linked link summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := ARM64.executes load.actualEntry s entry
  refine ⟨call_target p load linked.2.2.1, t, trace, fetched, ret, ret.1.trans link, bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (ARM64.before s).establishes history
  · simpa only [if_pos event, ARM64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, ARM64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

theorem linux_rv : LinuxRVExpected := by
  intro load e history base linked ra summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := RISCV64.executes e
  refine ⟨call_target .linuxRV load linked.2.2.1, t, trace, fetched, ret, ret.1.trans (congrArg some ra), bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (RISCV64.before e).establishes history
  · simpa only [if_pos event, RISCV64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, RISCV64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

theorem linux_x86 : X86Expected .linuxX86 := x86 _
theorem windows_x86 : X86Expected .windowsX86 := x86 _
theorem macos_x86 : X86Expected .macosX86 := x86 _

theorem linux_arm : ARMExpected .linuxArm := arm _
theorem windows_arm : ARMExpected .windowsArm := arm _
theorem macos_arm : ARMExpected .macosArm := arm _

end Quic.PersistentCongestion.Linked
