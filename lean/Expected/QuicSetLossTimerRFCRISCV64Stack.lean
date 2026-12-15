import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def FirstStepExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base stack : Word) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack →
    Sail.BitVec.access base 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s base (halfword 0) (halfword 2) →
    ∃ t, Fetched base s [(base, none, none)] t ∧
      t = put (put (put s .nextPC (base + 2)) .x2 (stack - 64)) .PC (base + 2)

def savedRegister (i : Fin 5) : BitVec 5 :=
  [1, 18, 19, 20, 9][i.val]'(by exact i.isLt)

def saveOffset (i : Fin 5) : Nat := 2 + 2 * i.val

def stackSlot (sp : Word) (i : Fin 5) : Word := sp + BitVec.ofNat 64 (8 * i.val)

def StackStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp value physical : Word) (s : RAMMachine) (i : Fin 5),
    let pc := base + BitVec.ofNat 64 (saveOffset i)
    let next := base + BitVec.ofNat 64 (saveOffset i + 2)
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    (rX_bits (.Regidx (savedRegister i))).run stage = .ok value stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword (saveOffset i)) (halfword (saveOffset i + 2)) →
    OrdinaryWordWrite stage (stackSlot sp i) physical →
    (stackSlot sp i).toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, none, some (stackSlot sp i, 8))] t ∧
      t = put (patchWord stage physical value) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
