import Expected.QuicHpMaskARM64
import Expected.QuicHpMaskX86_64
import Expected.QuicHpMaskRISCV64

namespace Quic.HpMask

/-- Capacity and separation at the exact call-site addresses. -/
def CtrLayoutExpected : Prop :=
  ∀ profile slide entry, EntryLayout profile entry → (profile.call slide entry).wellFormed

/-- All source instructions in the linked ARM64 symbol decode. The last three
instructions in the key-copy block use the public CTR status and fixed offsets. -/
def ARM64DecodeExpected : Prop :=
  ∀ profile slide, profile = .linuxArm64 ∨ profile = .macosArm64 ∨ profile = .windowsArm64 →
    let p := ARM64.program profile (slide + profile.wrapper)
    (ARM64.words profile).length = 39 ∧
    List.all (ARM64.words profile) (fun w => (Arm64.decode w).isSome) = true ∧
    p.fetch (slide + profile.wrapper + 108) = some (.bl (profile.ctr - (profile.wrapper + 108))) ∧
    Arm64.decode 0xb5000060 = some (.cbz .W64 true .x0 12)

/-- Every x86-64 table entry covers its exact encoded byte interval. The only
outbound instruction is the direct call, and the status branch skips precisely
the two loads and two stores of the result block. -/
def X86DecodeExpected : Prop :=
  ∀ profile, profile = .linuxX86 ∨ profile = .macosX86 ∨ profile = .windowsX86 →
    (X86_64.image profile).length = 153 ∧
    (X86_64.sites profile).all (fun s =>
      s.bytes.length == s.instr.len && ((X86_64.image profile).drop s.offset).take s.bytes.length == s.bytes) = true ∧
    profile.wrapper + 112 + X86_64.callDisplacement profile = profile.ctr ∧
    ((X86_64.sites profile).find? (·.offset == 115)).map (·.instr) = some ⟨.jcc .ne 18, 2⟩

end Quic.HpMask
