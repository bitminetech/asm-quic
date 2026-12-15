import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def maskOffset (initial : Bool) : Nat := if initial then 262 else 174

def MaskExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base value : Word) (s : RAMMachine) (initial : Bool),
    s.regs.get? .PC = some (base + BitVec.ofNat 64 (maskOffset initial)) →
    s.regs.get? .x5 = some value →
    Sail.BitVec.access (base + BitVec.ofNat 64 (maskOffset initial)) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + BitVec.ofNat 64 (maskOffset initial)) (halfword (maskOffset initial)) (halfword (maskOffset initial + 2)) →
    ∃ t, Fetched base s [(base + BitVec.ofNat 64 (maskOffset initial), none, none)] t ∧
      t = put (put (put s .nextPC (base + BitVec.ofNat 64 (maskOffset initial + 4))) .x5 (value &&& 8)) .PC (base + BitVec.ofNat 64 (maskOffset initial + 4))

end Quic.SetLossTimer.RFC9002.RISCV64
