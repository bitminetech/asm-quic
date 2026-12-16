import Proofs.RISCV64ResidentWord

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

theorem resident_three_registers (footprint : Nat → Prop) (s : RAMMachine)
    (r1 : Register) (v1 : RegisterType r1) (h1 : ScratchRegister r1)
    (r2 : Register) (v2 : RegisterType r2) (h2 : ScratchRegister r2)
    (r3 : Register) (v3 : RegisterType r3) (h3 : ScratchRegister r3) :
    ResidentFrame footprint s (put (put (put s r1 v1) r2 v2) r3 v3) := by
  exact resident_trans (resident_trans (resident_put footprint s r1 v1 h1)
    (resident_put footprint _ r2 v2 h2)) (resident_put footprint _ r3 v3 h3)

end Quic.RISCV64.LinuxRAM
