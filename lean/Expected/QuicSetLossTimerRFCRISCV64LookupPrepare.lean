import Expected.QuicSetLossTimerRFCRISCV64LossSelect
import Expected.QuicSetLossTimerRFCRISCV64ScratchStore
import Expected.QuicSetLossTimerRFCRISCV64LookupPointers

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def lookupStart (probe : Bool) : Nat := if probe then 138 else 20

def lookupMoved (base : Word) (probe : Bool) (s : RAMMachine) (index : Word) : RAMMachine :=
  registerAt s base (lookupStart probe + 2) .x11 index

def lookupSaved (base : Word) (probe : Bool) (s : RAMMachine) (index physical : Word) : RAMMachine :=
  let off := lookupStart probe + 4
  setPC (patchWord (stageAt (lookupMoved base probe s index) base off) physical index) base off

def lookupInput (base : Word) (probe : Bool) (s : RAMMachine) (index sp physical : Word) : RAMMachine :=
  registerAt (lookupSaved base probe s index physical) base (lookupStart probe + 6) .x10 (sp + 48)

def lookupPrepared (base : Word) (probe : Bool) (s : RAMMachine) (index sp physical : Word) : RAMMachine :=
  registerAt (lookupInput base probe s index sp physical) base (lookupStart probe + 8) .x11 (sp + 56)

def lookupSetupTrace (base sp : Word) (probe : Bool) : List Event :=
  let start := lookupStart probe
  [(atOffset base start, none, none), (atOffset base (start + 2), none, some (sp + 48, 8)),
    (atOffset base (start + 4), none, none), (atOffset base (start + 6), none, none)]

def LookupPrepareExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp physical index : Word) (s : RAMMachine) (probe : Bool),
    let off := lookupStart probe
    let moved := lookupMoved base probe s index
    let stored := lookupSaved base probe s index physical
    let input := lookupInput base probe s index sp physical
    let prepared := lookupPrepared base probe s index sp physical
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x2 = some sp →
    s.regs.get? .x18 = some index →
    SiteGrant mapping base s off →
    SiteGrant mapping base moved (off + 2) →
    SiteGrant mapping base stored (off + 4) →
    SiteGrant mapping base input (off + 6) →
    OrdinaryWordWrite (stageAt moved base (off + 4)) (sp + 48) physical →
    (sp + 48).toNat % 8 = 0 →
    Fetched base s (lookupSetupTrace base sp probe) prepared ∧
    prepared.regs.get? .PC = some (atOffset base (off + 8)) ∧
    prepared.regs.get? .x10 = some (sp + 48) ∧ prepared.regs.get? .x11 = some (sp + 56) ∧
    prepared.regs.get? .x2 = some sp ∧ prepared.regs.get? .x9 = s.regs.get? .x9 ∧
    prepared.regs.get? .x18 = some index ∧ prepared.regs.get? .x19 = s.regs.get? .x19 ∧
    prepared.mem = (patchWord s physical index).mem

end Quic.SetLossTimer.RFC9002.RISCV64
