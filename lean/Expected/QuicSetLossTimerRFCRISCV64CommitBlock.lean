import Expected.QuicSetLossTimerRFCRISCV64Commit
import Expected.QuicSetLossTimerRFCRISCV64CommitAddress
import Expected.QuicSetLossTimerRFCRISCV64Status

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def commitAddressState (s : RAMMachine) (base conn : Word) : RAMMachine :=
  put (put (put s .nextPC (base + 328)) .x31 (conn + 2047)) .PC (base + 328)

def commitMemoryState (s : RAMMachine) (base physical value : Word) : RAMMachine :=
  put (patchWord (put s .nextPC (base + 332)) physical value) .PC (base + 332)

def statusState (s : RAMMachine) (base : Word) : RAMMachine :=
  put (put (put s .nextPC (base + 334)) .x10 0) .PC (base + 334)

def CommitBlockExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn value physical : Word) (s : RAMMachine),
    let addressed := commitAddressState s base conn
    let written := commitMemoryState addressed base physical value
    let stage := put addressed .nextPC (base + 332)
    s.regs.get? .PC = some (base + 324) →
    s.regs.get? .x9 = some conn →
    s.regs.get? .x19 = some value →
    (∀ off : Fin 3, Sail.BitVec.access (base + [324, 328, 332][off.val]'(by exact off.isLt)) 0 = 0#1) →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run addressed = .ok true addressed →
    (currentlyEnabled .Ext_Zca).run written = .ok true written →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_Zicfilp).run addressed = .ok false addressed →
    InitialFetchGranules mapping s (base + 324) (halfword 324) (halfword 326) →
    InitialFetchGranules mapping addressed (base + 328) (halfword 328) (halfword 330) →
    InitialFetchGranules mapping written (base + 332) (halfword 332) (halfword 334) →
    OrdinaryWordWrite stage (conn + 2304) physical →
    (conn + 2304).toNat % 8 = 0 →
    Fetched base s [(base + 324, none, none), (base + 328, none, some (conn + 2304, 8)),
      (base + 332, none, none)] (statusState written base)

end Quic.SetLossTimer.RFC9002.RISCV64
