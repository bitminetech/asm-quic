import Expected.QuicSetLossTimerRFCRISCV64PeriodSetup
import Expected.QuicSetLossTimerRFCRISCV64PeriodCall

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def periodCallIndex (fallback : Bool) : Fin 4 := if fallback then 3 else 2

structure PeriodRunGrant (mapping : LinuxMapping) (base : Word) (fallback : Bool) (s : RAMMachine) : Prop where
  site : SiteGrant mapping base s (periodSetupStart fallback + 10)
  destination : Sail.BitVec.access ((base + Artifact.calleeOffset .linuxRV .pto)) 0 = 0#1
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  stageCompressed : (currentlyEnabled .Ext_Zca).run (stageAt s base (periodSetupStart fallback + 14)) =
    .ok true (stageAt s base (periodSetupStart fallback + 14))

def PeriodRun (base : Word) (s : RAMMachine) (events : List Quic.PTOPeriod.Event) (t : RAMMachine) : Prop :=
  Quic.PTOPeriodUncapped.RISCV64.FetchedFull (base + Artifact.calleeOffset .linuxRV .pto) s events t ∧
  Unchanged s t

def PeriodRunExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index physical : Word) (s : RAMMachine) (fallback : Bool)
    (recovery : Recovery) (leaf : Quic.PTOPeriodUncapped.RISCV64.FullContext)
    (output : Quic.PTOPeriodUncapped.RISCV64.OutputRAM leaf),
    let off := periodSetupStart fallback
    let moved := periodConn base fallback s conn
    let selected := periodIndex base fallback s conn index
    let saved := periodSaved base fallback s conn index physical
    let input := periodInput base fallback s conn index sp physical
    let prepared := periodPrepared base fallback s conn index sp physical
    let slot := periodSpace fallback index
    let expected := Quic.PTOPeriodUncapped.period slot recovery.smooth recovery.variance recovery.delay recovery.backoff
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn → s.regs.get? .x18 = some index →
    SiteGrant mapping base s off →
    SiteGrant mapping base moved (off + 2) →
    SiteGrant mapping base selected (off + 4) →
    SiteGrant mapping base saved (off + 6) →
    SiteGrant mapping base input (off + 8) →
    OrdinaryWordWrite (stageAt selected base (off + 6)) (sp + 48) physical →
    (sp + 48).toNat % 8 = 0 →
    PeriodRunGrant mapping base fallback prepared →
    leaf.p.base = (base + Artifact.calleeOffset .linuxRV .pto) →
    leaf.p.target = atOffset base (off + 14) →
    leaf.p.entry = afterCall base prepared (periodCallIndex fallback) →
    Quic.PTOPeriodUncapped.RISCV64.inputs leaf.toContext =
      ⟨slot, recovery.smooth, recovery.variance, recovery.delay, recovery.backoff⟩ →
    ∃ t,
      Fetched base s (periodSetupTrace base sp fallback ++ [(atOffset base (off + 10), none, none)]) leaf.p.entry ∧
      PeriodRun base leaf.p.entry
        (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf) t ∧
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf).length ≤ 30 ∧
      leaf.p.conn = conn ∧ leaf.p.spacePtr = sp + 48 ∧ leaf.p.outPtr = sp + 56 ∧
      t.regs.get? .PC = some (atOffset base (off + 14)) ∧
      t.regs.get? .x10 = some expected.1 ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x18 = some index ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧
      t.mem = (match expected.2 with
        | some value => (patchWord (patchWord s physical slot) output.physical value).mem
        | none => (patchWord s physical slot).mem)

end Quic.SetLossTimer.RFC9002.RISCV64
