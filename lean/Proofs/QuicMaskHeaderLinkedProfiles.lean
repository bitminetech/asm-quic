import Expected.QuicMaskHeaderLinkedProfiles
import Proofs.QuicMaskHeaderARM64
import Proofs.QuicMaskHeaderRISCV64Execution
import Proofs.QuicMaskHeaderX86_64

namespace Quic.MaskHeader.LinkedProfiles

private theorem arm64 (address : BitVec 64) : arm64At address :=
  ⟨fun slide => ARM64.equal.1 (slide + address), ARM64.equal.2⟩

private theorem x86 (address : BitVec 64) : x86At address :=
  ⟨fun slide => X86_64.equal.1 (slide + address), X86_64.equal.2⟩

theorem equal : Expected :=
  ⟨arm64 _, arm64 _, arm64 _, x86 _, x86 _, x86 _,
    ⟨fun _ c _ => RISCV64.equal.1 c, RISCV64.equal.2⟩⟩

end Quic.MaskHeader.LinkedProfiles
