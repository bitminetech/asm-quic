import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def multiplyOffset (high : Bool) : Nat := if high then 104 else 100

def lowProduct (rx : Word) : Word := BitVec.ofNat 64 (3 * rx.toNat)
def highProduct (rx : Word) : Word := BitVec.ofNat 64 (3 * rx.toNat / 2^64)

def multiplyState (s : RAMMachine) (base rx : Word) (high : Bool) : RAMMachine :=
  let next := base + BitVec.ofNat 64 (multiplyOffset high) + 4
  let stage := put s .nextPC next
  let write := if high then put stage .x28 (highProduct rx) else put stage .x7 (lowProduct rx)
  put write .PC next

def CreditMultiplyExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base rx : Word) (s : RAMMachine) (high : Bool),
    let off := multiplyOffset high
    let pc := base + BitVec.ofNat 64 off
    let stage := put s .nextPC (pc + 4)
    s.regs.get? .PC = some pc →
    (rX_bits (.Regidx 5)).run stage = .ok rx stage →
    (rX_bits (.Regidx 6)).run stage = .ok 3 stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_M).run s = .ok true s →
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    Fetched base s [(pc, none, none)] (multiplyState s base rx high)

end Quic.SetLossTimer.RFC9002.RISCV64
