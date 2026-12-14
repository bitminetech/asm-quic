import Expected.QuicCidPutRoster
import Expected.QuicCidPutARM64

noncomputable section
namespace Quic.CidPut.Linked

open Quic.Baseline

def LinuxArmExpected : Prop := Equal (linkedRequirements (ARM64.model .linux))
def WindowsArmExpected : Prop := Equal (linkedRequirements (ARM64.model .windows))
def MacosArmExpected : Prop := Equal (linkedRequirements (ARM64.model .macos))

end Quic.CidPut.Linked
