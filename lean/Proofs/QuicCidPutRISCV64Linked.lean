import Expected.QuicCidPutRISCV64Linked
import Proofs.QuicCidPutRoster
import Proofs.QuicCidPutRISCV64

noncomputable section
namespace Quic.CidPut.Linked

theorem rvImage :
    ((receipt .linuxRV).image ++ (receipt .linuxRV).fetchSuffix).map UInt8.toBitVec = RISCV64.imageBytes ∧
    (receipt .linuxRV).image = RISCV64.model.image := by decide +kernel

theorem linux_rv_equal : LinuxRVExpected := loadedEqual RISCV64.linux_equal

end Quic.CidPut.Linked
