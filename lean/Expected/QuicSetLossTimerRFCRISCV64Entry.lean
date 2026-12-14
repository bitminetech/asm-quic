import Expected.QuicSetLossTimerRFCRISCV64LossSelect
import Expected.QuicSetLossTimerRFCRISCV64Setup
import Expected.QuicSetLossTimerRFCRISCV64ClockSave

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def entrySaved (base sp : Word) (s : RAMMachine) (values physical : Nat → Word) : Nat → RAMMachine
  | 0 => registerAt s base 2 .x2 sp
  | i + 1 =>
    let next := 2 + 2 * (i + 1)
    setPC (patchWord (stageAt (entrySaved base sp s values physical i) base next)
      (physical i) (values i)) base next

def entryTrace (base sp : Word) : List Event :=
  [(base, none, none)] ++ List.ofFn (fun i : Fin 5 =>
    (atOffset base (saveOffset i), none, some (stackSlot sp i, 8))) ++
  [(atOffset base 12, none, none), (atOffset base 14, none, some (sp + 40, 8)),
    (atOffset base 16, none, none), (atOffset base 18, none, none)]

def EntryExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base stack conn clock clockPhysical : Word) (s : RAMMachine)
    (values physical : Nat → Word),
    let sp := stack - 64
    let saved := entrySaved base sp s values physical 5
    let connected := registerAt saved base 14 .x9 conn
    let clockSaved := setPC (patchWord (stageAt connected base 16) clockPhysical clock) base 16
    let initialized := registerAt clockSaved base 18 .x19 unset
    let ready := registerAt initialized base 20 .x18 0
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    SiteGrant mapping base s 0 →
    (∀ i : Fin 5, let before := entrySaved base sp s values physical i.val
      let staged := stageAt before base (saveOffset i + 2)
      SiteGrant mapping base before (saveOffset i) ∧
      (rX_bits (.Regidx (savedRegister i))).run staged = .ok (values i.val) staged ∧
      OrdinaryWordWrite staged (stackSlot sp i) (physical i.val) ∧
      (stackSlot sp i).toNat % 8 = 0) →
    SiteGrant mapping base saved 12 →
    SiteGrant mapping base connected 14 →
    OrdinaryWordWrite (stageAt connected base 16) (sp + 40) clockPhysical →
    (sp + 40).toNat % 8 = 0 →
    SiteGrant mapping base clockSaved 16 →
    SiteGrant mapping base initialized 18 →
    Fetched base s (entryTrace base sp) ready ∧
      ready.regs.get? .PC = some (atOffset base 20) ∧
      ready.regs.get? .x2 = some sp ∧ ready.regs.get? .x9 = some conn ∧
      ready.regs.get? .x18 = some 0 ∧ ready.regs.get? .x19 = some unset ∧
      ready.mem = (patchWord saved clockPhysical clock).mem

end Quic.SetLossTimer.RFC9002.RISCV64
