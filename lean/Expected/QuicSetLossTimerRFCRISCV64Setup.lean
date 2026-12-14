import Expected.QuicSetLossTimerRFCRISCV64Stack

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def initOffset : Fin 3 → Nat
  | 0 => 12
  | 1 => 16
  | _ => 18

def initEffect (i : Fin 3) (s : RAMMachine) (conn : Word) : RAMMachine :=
  match i with
  | 0 => put s .x9 conn
  | 1 => put s .x19 (-1)
  | _ => put s .x18 0

def InitExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn : Word) (s : RAMMachine) (i : Fin 3),
    let pc := base + BitVec.ofNat 64 (initOffset i)
    let next := base + BitVec.ofNat 64 (initOffset i + 2)
    s.regs.get? .PC = some pc →
    (i = 0 → s.regs.get? .x10 = some conn) →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword (initOffset i)) (halfword (initOffset i + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = put (initEffect i (put s .nextPC next) conn) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
