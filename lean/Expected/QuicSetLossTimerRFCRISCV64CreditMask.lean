import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditMaskExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base value : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + BitVec.ofNat 64 (82)) →
    s.regs.get? .x5 = some value →
    Sail.BitVec.access (base + BitVec.ofNat 64 (82)) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + BitVec.ofNat 64 (82)) (halfword (82)) (halfword (82 + 2)) →
    ∃ t, Fetched base s [(base + BitVec.ofNat 64 (82), none, none)] t ∧
      t = put (put (put s .nextPC (base + BitVec.ofNat 64 (82 + 4))) .x5 (value &&& 32)) .PC (base + BitVec.ofNat 64 (82 + 4))

end Quic.SetLossTimer.RFC9002.RISCV64
