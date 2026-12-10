import Expected.QuicHpMaskX86_64Wrapper
import Expected.QuicHpMaskARM64Wrapper
import Expected.QuicHpMaskRISCV64Wrapper

namespace Quic.HpMask

namespace X86_64
def EqualExpected : Prop := WrapperExpected
end X86_64

namespace ARM64
def EqualExpected : Prop := WrapperExpected
end ARM64

namespace RISCV64
def EqualExpected : Prop := WrapperExpected
end RISCV64

/-- For each pinned link, equality is between the fetched wrapper result and
the pinned EthLib block, under that wrapper's actual linked CTR and host
premises. x86-64 and ARM64 quantify over their three registered OS profiles
and use each profile's own wrapper bytes and call operand. -/
def LinkedEqualExpected : Profile → Prop
  | .linuxX86 | .macosX86 | .windowsX86 => X86_64.EqualExpected
  | .linuxArm64 | .macosArm64 | .windowsArm64 => ARM64.EqualExpected
  | .linuxRiscv64 => RISCV64.EqualExpected

def AllLinkedEqualExpected : Prop := ∀ profile, LinkedEqualExpected profile

end Quic.HpMask
