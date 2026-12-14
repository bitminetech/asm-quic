import Expected.QuicSetLossTimerRFCPath
import Expected.QuicSetLossTimerRFCRISCV64Transaction

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word)

def spaceEntry (base : Word) : Word := base - 5008
def periodEntry (base : Word) : Word := base + Artifact.calleeOffset .linuxRV .pto

def advance (base : Word) (s : RAMMachine) : Option RAMMachine :=
  let pc := (s.regs.get? .PC).getD 0
  let exec := if (pc - base).toNat < 512 then execute
    else if (pc - spaceEntry base).toNat < 64 then Quic.Space.RISCV64.executeSite
    else Quic.PTOPeriodUncapped.RISCV64.executeFull
  match (retireFetched exec).run s with
  | .ok true t => some t
  | _ => none

def Until (base ret : Word) := Prefix (advance base) (fun s => s.regs.get? .PC = some ret)

end Quic.SetLossTimer.RFC9002.RISCV64
