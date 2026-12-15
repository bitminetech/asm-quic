import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def pointerOffset (i : Fin 4) : Nat := [24, 26, 142, 144][i.val]'(by exact i.isLt)

def lookupPointer (i : Fin 4) (s : RAMMachine) (sp : Word) : RAMMachine :=
  if i.val % 2 = 0 then put s .x10 (sp + 48) else put s .x11 (sp + 56)

def LookupPointersExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine) (i : Fin 4),
    let off := pointerOffset i
    let pc := base + BitVec.ofNat 64 off
    let next := base + BitVec.ofNat 64 (off + 2)
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
       t = put (lookupPointer i stage sp) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
