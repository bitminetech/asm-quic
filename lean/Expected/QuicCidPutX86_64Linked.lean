import Expected.QuicCidPutRoster
import Expected.QuicCidPutX86_64

noncomputable section
namespace Quic.CidPut.Linked

open Quic.Baseline

def LinuxX86Expected : Prop := Equal (linkedRequirements (X86_64.model .linux))
def WindowsX86Expected : Prop := Equal (linkedRequirements (X86_64.model .windows))
def MacosX86Expected : Prop := Equal (linkedRequirements (X86_64.model .macos))

end Quic.CidPut.Linked
