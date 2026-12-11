import Expected.QuicCidPutLinked
import Proofs.QuicCidPutX86_64
import Proofs.QuicCidPutARM64
import Proofs.QuicCidPutRISCV64

noncomputable section
namespace Quic.CidPut.Linked

open Contract
open Quic.Baseline
open Quic.Copy (address)
open Quic.Put24.Contract (Profile)

theorem roster : RosterExpected := by
  intro p
  cases p <;> decide +kernel

theorem resume {p : Profile} {m : Model p}
    (output : RecordResult m) (ret : Returned m) : ReachContinuation m := by
  intro load s t h run
  obtain ⟨entry, _, _, _, call, member, site, _, extent, separate, _, continuationBytes⟩ := h
  obtain ⟨_, _, frame⟩ := output load s t entry run
  refine ⟨loading p load, (ret load s t entry run).1, call, member, site, ?_⟩
  intro i hi
  have next : address (continuation load) i = address load.actualCall (p.callLength + i) := by
    apply addressOf
  have within : (region load.actualCall (p.callLength + call.next.length)).Contains
      (address (continuation load) i) := by
    rw [next]
    exact insideOf extent (show p.callLength + i < p.callLength + call.next.length by omega)
  have outside : ¬ (region (m.key load s).dst 32).Contains (address (continuation load) i) :=
    fun written => separate _ written within
  exact (frame _ outside).trans (continuationBytes i hi)

theorem loadedEqual {p : Profile} {m : Model p} (h : Equal (requirements m)) :
    Equal (linkedRequirements m) := by
  have status : Results (loaded m) (fun _ _ t => m.status t = 0) :=
    fun l s t e r => h.referenceStatus l s t e.1 r
  have record : RecordResult (loaded m) :=
    fun l s t e r => h.referenceOutput l s t e.1 r
  have footprint : TraceFootprint (loaded m) :=
    fun l s e event mem => h.memoryBounds l s e.1 event mem
  have returned : Returned (loaded m) :=
    fun l s t e r => h.callingConvention.2 l s t e.1 r
  have bounded : Bounded (loaded m) :=
    ⟨fun l s e => h.terminationAndBounds.1 l s e.1, fun l s e => h.terminationAndBounds.2 l s e.1⟩
  have interaction : Interaction (loaded m) :=
    fun l s e => h.interactionReference l s e.1
  refine { equalOf status record footprint returned bounded interaction with
    integrationClaims := ⟨interaction, roster, resume h.referenceOutput h.callingConvention.2⟩ }

theorem x86Images :
    (receipt .linuxX86).image = X86_64.image ∧
    (receipt .windowsX86).image = X86_64.image ∧
    (receipt .macosX86).image = X86_64.image := by decide +kernel

theorem armImages :
    (receipt .linuxArm).image = ARM64.image ∧
    (receipt .windowsArm).image = ARM64.image ∧
    (receipt .macosArm).image = ARM64.image := by decide +kernel

theorem rvImage :
    ((receipt .linuxRV).image ++ (receipt .linuxRV).fetchSuffix).map UInt8.toBitVec = RISCV64.imageBytes ∧
    (receipt .linuxRV).image = RISCV64.model.image := by decide +kernel

theorem linux_x86_equal : LinuxX86Expected := loadedEqual X86_64.linux_equal
theorem windows_x86_equal : WindowsX86Expected := loadedEqual X86_64.windows_equal
theorem macos_x86_equal : MacosX86Expected := loadedEqual X86_64.macos_equal
theorem linux_arm_equal : LinuxArmExpected := loadedEqual ARM64.linux_equal
theorem windows_arm_equal : WindowsArmExpected := loadedEqual ARM64.windows_equal
theorem macos_arm_equal : MacosArmExpected := loadedEqual ARM64.macos_equal
theorem linux_rv_equal : LinuxRVExpected := loadedEqual RISCV64.linux_equal

end Quic.CidPut.Linked
