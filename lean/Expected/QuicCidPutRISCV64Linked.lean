import Expected.QuicCidPutRoster
import Expected.QuicCidPutRISCV64

noncomputable section
namespace Quic.CidPut.Linked

open Quic.Baseline

def LinuxRVExpected : Prop := Equal (linkedRequirements RISCV64.model)

end Quic.CidPut.Linked
