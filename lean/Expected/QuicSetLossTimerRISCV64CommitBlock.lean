import Expected.QuicSetLossTimerRISCV64Commit
import Expected.QuicSetLossTimerRISCV64CommitAddress
import Expected.QuicSetLossTimerRISCV64Status

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def commitAddressState (s : RAMMachine) (base conn : Word) : RAMMachine :=
  put (put (put s .nextPC (base + 244)) .x31 (conn + 2047)) .PC (base + 244)

def commitMemoryState (s : RAMMachine) (base physical value : Word) : RAMMachine :=
  put (patchWord (put s .nextPC (base + 248)) physical value) .PC (base + 248)

def statusState (s : RAMMachine) (base : Word) : RAMMachine :=
  put (put (put s .nextPC (base + 250)) .x10 0) .PC (base + 250)

def CommitBlockExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn value physical : Word) (s : RAMMachine),
    let addressed := commitAddressState s base conn
    let written := commitMemoryState addressed base physical value
    let stage := put addressed .nextPC (base + 248)
    s.regs.get? .PC = some (base + 240) →
    s.regs.get? .x9 = some conn →
    s.regs.get? .x19 = some value →
    (∀ off : Fin 3, Sail.BitVec.access (base + [240, 244, 248][off.val]'(by exact off.isLt)) 0 = 0#1) →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run addressed = .ok true addressed →
    (currentlyEnabled .Ext_Zca).run written = .ok true written →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_Zicfilp).run addressed = .ok false addressed →
    InitialFetchGranules mapping s (base + 240) (halfword 240) (halfword 242) →
    InitialFetchGranules mapping addressed (base + 244) (halfword 244) (halfword 246) →
    InitialFetchGranules mapping written (base + 248) (halfword 248) (halfword 250) →
    OrdinaryWordWrite stage (conn + 2304) physical →
    (conn + 2304).toNat % 8 = 0 →
    Fetched base s [(base + 240, none, none), (base + 244, none, some (conn + 2304, 8)),
      (base + 248, none, none)] (statusState written base)

end Quic.SetLossTimer.RISCV64
