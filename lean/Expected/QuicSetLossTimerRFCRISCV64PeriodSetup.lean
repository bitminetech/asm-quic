import Expected.QuicSetLossTimerRFCRISCV64LossSelect
import Expected.QuicSetLossTimerRFCRISCV64ScratchStore

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def periodSetupStart (fallback : Bool) : Nat := if fallback then 280 else 182

def periodSpace (fallback : Bool) (index : Word) : Word := if fallback then 0 else index

def periodConn (base : Word) (fallback : Bool) (s : RAMMachine) (conn : Word) : RAMMachine :=
  registerAt s base (periodSetupStart fallback + 2) .x10 conn

def periodIndex (base : Word) (fallback : Bool) (s : RAMMachine) (conn index : Word) : RAMMachine :=
  registerAt (periodConn base fallback s conn) base (periodSetupStart fallback + 4) .x11
    (periodSpace fallback index)

def periodSaved (base : Word) (fallback : Bool) (s : RAMMachine) (conn index physical : Word) : RAMMachine :=
  let next := periodSetupStart fallback + 6
  setPC (patchWord (stageAt (periodIndex base fallback s conn index) base next) physical
    (periodSpace fallback index)) base next

def periodInput (base : Word) (fallback : Bool) (s : RAMMachine) (conn index sp physical : Word) : RAMMachine :=
  registerAt (periodSaved base fallback s conn index physical) base (periodSetupStart fallback + 8) .x11 (sp + 48)

def periodPrepared (base : Word) (fallback : Bool) (s : RAMMachine) (conn index sp physical : Word) : RAMMachine :=
  registerAt (periodInput base fallback s conn index sp physical) base (periodSetupStart fallback + 10) .x12 (sp + 56)

def periodSetupTrace (base sp : Word) (fallback : Bool) : List Event :=
  let off := periodSetupStart fallback
  [(atOffset base off, none, none), (atOffset base (off + 2), none, none),
    (atOffset base (off + 4), none, some (sp + 48, 8)),
    (atOffset base (off + 6), none, none), (atOffset base (off + 8), none, none)]

def PeriodSetupExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index physical : Word) (s : RAMMachine) (fallback : Bool),
    let off := periodSetupStart fallback
    let moved := periodConn base fallback s conn
    let selected := periodIndex base fallback s conn index
    let saved := periodSaved base fallback s conn index physical
    let input := periodInput base fallback s conn index sp physical
    let prepared := periodPrepared base fallback s conn index sp physical
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn → s.regs.get? .x18 = some index →
    SiteGrant mapping base s off →
    SiteGrant mapping base moved (off + 2) →
    SiteGrant mapping base selected (off + 4) →
    SiteGrant mapping base saved (off + 6) →
    SiteGrant mapping base input (off + 8) →
    OrdinaryWordWrite (stageAt selected base (off + 6)) (sp + 48) physical →
    (sp + 48).toNat % 8 = 0 →
    Fetched base s (periodSetupTrace base sp fallback) prepared ∧
    prepared.regs.get? .PC = some (atOffset base (off + 10)) ∧
    prepared.regs.get? .x10 = some conn ∧ prepared.regs.get? .x11 = some (sp + 48) ∧
    prepared.regs.get? .x12 = some (sp + 56) ∧ prepared.regs.get? .x2 = some sp ∧
    prepared.regs.get? .x9 = some conn ∧ prepared.regs.get? .x18 = some index ∧
    prepared.regs.get? .x19 = s.regs.get? .x19 ∧ prepared.regs.get? .x20 = s.regs.get? .x20 ∧
    prepared.mem = (patchWord s physical (periodSpace fallback index)).mem

end Quic.SetLossTimer.RFC9002.RISCV64
