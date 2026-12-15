import Expected.QuicSetLossTimerRFCRISCV64LookupRun
import Expected.QuicSetLossTimerRFCRISCV64PeriodRun
import Expected.QuicSetLossTimerRFCRISCV64ProbeDeadline

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def ptoOrigin (fallback : Bool) (r : Recovery) (kind : Space) : Word :=
  if fallback then r.now else (r.space kind).lastSent

structure PeriodComputationEntry
    (base sp conn index space clock : Word) (s : RAMMachine) (fallback : Bool) (r : Recovery) (kind : Space) where
  before : LinuxMapping
  after : LinuxMapping
  physical : Word
  leaf : Quic.PTOPeriodUncapped.RISCV64.FullContext
  output : Quic.PTOPeriodUncapped.RISCV64.OutputRAM leaf
  valueStatus : Word
  clockStatus : Word
  originStatus : Word
  valueMode : SATPMode
  clockMode : SATPMode
  originMode : SATPMode
  move : SiteGrant before base s (periodSetupStart fallback)
  select : SiteGrant before base (periodConn base fallback s conn) (periodSetupStart fallback + 2)
  save : SiteGrant before base (periodIndex base fallback s conn index) (periodSetupStart fallback + 4)
  input : SiteGrant before base (periodSaved base fallback s conn index physical) (periodSetupStart fallback + 6)
  outputPointer : SiteGrant before base (periodInput base fallback s conn index sp physical) (periodSetupStart fallback + 8)
  write : OrdinaryWordWrite (stageAt (periodIndex base fallback s conn index) base (periodSetupStart fallback + 6))
    (sp + 48) physical
  aligned : (sp + 48).toNat % 8 = 0
  call : PeriodRunGrant before base fallback (periodPrepared base fallback s conn index sp physical)
  callee : leaf.p.base = (base + Artifact.calleeOffset .linuxRV .pto)
  returnPC : leaf.p.target = atOffset base (periodSetupStart fallback + 14)
  entered : leaf.p.entry = afterCall base (periodPrepared base fallback s conn index sp physical)
    (periodCallIndex fallback)
  inputMap : Projects leaf.map leaf.p.entry (sp + 48) physical
  stableConnection :
    let data := Quic.PTOPeriodUncapped.RISCV64.inputs leaf.toContext
    data.smooth = r.smooth ∧ data.variance = r.variance ∧ data.delay = r.delay ∧ data.count = r.backoff
  selected : periodSpace fallback index = kind.id
  resultMap : ∀ u, Quic.PTOPeriodUncapped.RISCV64.FetchedFull (base + Artifact.calleeOffset .linuxRV .pto)
      leaf.p.entry (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf) u →
    u.regs.get? .x10 = some 0 → Projects after u (sp + 56) output.physical
  originVisible : mappedBytes after (originAddress fallback space clock) 8 = ptoOrigin fallback r kind
  valueGrants :
    ∀ u, Quic.PTOPeriodUncapped.RISCV64.FetchedFull ((base + Artifact.calleeOffset .linuxRV .pto)) leaf.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf) u →
    PeriodValueGrants after base sp (Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff).1
      u fallback valueStatus valueMode
  originGrants :
    let status := (Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff).1
    ∀ u v, Quic.PTOPeriodUncapped.RISCV64.FetchedFull ((base + Artifact.calleeOffset .linuxRV .pto)) leaf.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf) u →
    Fetched base u (periodValueTrace base sp status fallback) v →
    OriginGrants after base sp space clock v fallback clockStatus originStatus clockMode originMode
  deadlineGrants :
    let result := Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff
    ∀ u v, Quic.PTOPeriodUncapped.RISCV64.FetchedFull ((base + Artifact.calleeOffset .linuxRV .pto)) leaf.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf) u →
    Fetched base u (periodValueTrace base sp result.1 fallback ++ originTrace base sp space clock fallback) v →
    DeadlineGrants after base (ptoOrigin fallback r kind) (result.2.getD unset) v fallback

def PeriodComputationFetched (base sp conn index space clock : Word) (s t : RAMMachine)
    (fallback : Bool) (r : Recovery) (kind : Space)
    (entry : PeriodComputationEntry base sp conn index space clock s fallback r kind) : Prop :=
  let result := Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff
  let valueTrace := periodValueTrace base sp result.1 fallback
  let originEvents := originTrace base sp space clock fallback
  let capTrace := deadlineAddTrace base (ptoOrigin fallback r kind) (result.2.getD unset) fallback
  ∃ returned,
    Fetched base s (periodSetupTrace base sp fallback ++
      [(atOffset base (periodSetupStart fallback + 10), none, none)]) entry.leaf.p.entry ∧
    PeriodRun base entry.leaf.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace entry.leaf) returned ∧
    (Quic.PTOPeriodUncapped.RISCV64.fullTrace entry.leaf).length ≤ 30 ∧
    Fetched base returned ((valueTrace ++ originEvents) ++ capTrace) t ∧
    t.regs.get? .PC = some (atOffset base (deadlineAddSite fallback + 14)) ∧
    t.regs.get? .x5 = some (probeDeadline r kind (ptoOrigin fallback r kind)) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x18 = some index ∧
    t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = some space ∧
    t.mem = (match result.2 with
      | some value => (patchWord (patchWord s entry.physical kind.id) entry.output.physical value).mem
      | none => (patchWord s entry.physical kind.id).mem)

def ProbePeriodExpected : Prop :=
  ∀ (base sp conn index space clock : Word) (s : RAMMachine) (fallback : Bool)
    (r : Recovery) (kind : Space),
    s.regs.get? .PC = some (atOffset base (periodSetupStart fallback)) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some index → s.regs.get? .x20 = some space →
    ∀ entry : PeriodComputationEntry base sp conn index space clock s fallback r kind,
    ∃ t, PeriodComputationFetched base sp conn index space clock s t fallback r kind entry

end Quic.SetLossTimer.RFC9002.RISCV64
