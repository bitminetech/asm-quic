import Requirements.QuicSetLossTimerRFC9002
import Expected.QuicSetLossTimerRFCRISCV64LookupRun
import Expected.QuicSetLossTimerRFCRISCV64ProbeRead
import Expected.QuicSetLossTimerRFCRISCV64ProbeGate
import Expected.QuicSetLossTimerRFCRISCV64ProbePeriod
import Expected.QuicSetLossTimerRFCRISCV64ProbeAdvance

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

abbrev probeSkipped (r : Recovery) (kind : Space) : Prop :=
  (r.space kind).inFlight = 0 ∨ (kind = .application ∧ r.confirmed = false)

def probeLookupTrace (base sp : Word) :=
  trace .linuxRV ⟨base - 5008, sp + 48, sp + 56, sp, atOffset base 150⟩

def probeReadTrace (base sp conn index : Word) : List Quic.PTOPeriod.Event :=
  [(atOffset base 150, some (sp + 56, 8), none), (atOffset base 152, none, none), (atOffset base 154, none, none),
    (atOffset base 156, some (result index + conn + 488, 8), none)]

def probeUpdateTrace (base candidate previous : Word) : List Quic.PTOPeriod.Event :=
  [(atOffset base 222, none, none)] ++
    if candidate.toNat < previous.toNat then [(atOffset base 226, none, none)] else []

def ProbeReadGrants (mapping : LinuxMapping) (base sp conn index phys : Word) (s : RAMMachine)
    (scratchStatus flightStatus : Word) (scratchMode flightMode : SATPMode) : Prop :=
  let offset := result index
  let readResult := registerAt s base 152 .x10 offset
  let space := offset + conn
  let added := registerAt readResult base 154 .x10 space
  let addressed := registerAt added base 156 .x20 space
  Projects mapping s (sp + 56) phys ∧
  ReadGrant mapping base s 150 152 (sp + 56) scratchStatus scratchMode ∧
  SiteGrant mapping base readResult 152 ∧ SiteGrant mapping base added 154 ∧
  ReadGrant mapping base addressed 156 160 (space + 488) flightStatus flightMode

def ProbeGateGrants (mapping : LinuxMapping) (base conn index flight : Word) (s : RAMMachine)
    (flagsStatus : Word) (flagsMode : SATPMode) : Prop :=
  let flags := mappedBytes mapping (conn + 72) 8
  let flightTest := branchAt s base 164 228 (decide (flight = 0))
  let appConst := registerAt flightTest base 166 .x6 2
  let appTest := branchAt appConst base 170 182 (decide (index ≠ 2))
  let flagRead := registerAt appTest base 174 .x5 flags
  let flagMask := registerAt flagRead base 178 .x5 (flags &&& 8)
  BranchGrant mapping base s 160 228 ∧
  (flight ≠ 0 → SiteGrant mapping base flightTest 164) ∧
  (flight ≠ 0 → BranchGrant mapping base appConst 166 182) ∧
  (flight ≠ 0 → index = 2 → ReadGrant mapping base appTest 170 174 (conn + 72) flagsStatus flagsMode) ∧
  (flight ≠ 0 → index = 2 → MaskGrant mapping base flagRead 174) ∧
  (flight ≠ 0 → index = 2 → BranchGrant mapping base flagMask 178 228)

def ProbeUpdateGrants (mapping : LinuxMapping) (base candidate previous : Word) (s : RAMMachine) : Prop :=
  BranchGrant mapping base s 222 228 ∧ (candidate.toNat < previous.toNat →
    SiteGrant mapping base (branchAt s base 226 228 (decide (previous.toNat ≤ candidate.toNat))) 226)

def ProbeAdvanceGrants (mapping : LinuxMapping) (base index : Word) (s : RAMMachine) : Prop :=
  let incremented := registerAt s base 230 .x18 (index + 1)
  let compared := registerAt incremented base 232 .x5 3
  SiteGrant mapping base s 228 ∧ SiteGrant mapping base incremented 230 ∧ BranchGrant mapping base compared 232 138

structure ProbeIterationEntry (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery) (kind : Space) where
  before : LinuxMapping
  after : LinuxMapping
  scratch : Word
  load : Load .linuxRV
  leaf : Quic.Space.RISCV64.State
  scratchStatus : Word
  flightStatus : Word
  flagsStatus : Word
  scratchMode : SATPMode
  flightMode : SATPMode
  flagsMode : SATPMode
  move : SiteGrant before base s 138
  spill : SiteGrant before base (lookupMoved base true s kind.id) 140
  input : SiteGrant before base (lookupSaved base true s kind.id scratch) 142
  output : SiteGrant before base (lookupInput base true s kind.id sp scratch) 144
  scratchRAM : OrdinaryWordWrite (stageAt (lookupMoved base true s kind.id) base 142) (sp + 48) scratch
  aligned : (sp + 48).toNat % 8 = 0
  callGrant : LookupCallGrant before base true (lookupPrepared base true s kind.id sp scratch)
  entry : load.actualEntry = base - 5008
  call : load.actualCall = atOffset base 146
  leafAt : leaf.machine = afterCall base (lookupPrepared base true s kind.id sp scratch) (lookupCallIndex true)
  platform : LookupPlatform load leaf
  inputMap : Projects leaf.context.mapping leaf.machine (sp + 48) scratch
  flightVisible : mappedBytes after (result kind.id + conn + 488) 8 = (r.space kind).inFlight
  flagsVisible : mappedBytes after (conn + 72) 8 = r.flags
  reads : ∀ u, Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) u →
    ProbeReadGrants after base sp conn kind.id leaf.context.p.physical u.machine scratchStatus flightStatus scratchMode flightMode
  gate : ∀ ret v,
    Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) ret →
    Fetched base ret.machine (probeReadTrace base sp conn kind.id) v →
    ProbeGateGrants after base conn kind.id (r.space kind).inFlight v flagsStatus flagsMode
  inactiveAdvance : ∀ ret v w, probeSkipped r kind →
    Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) ret →
    Fetched base ret.machine (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    ProbeAdvanceGrants after base kind.id w
  periodEntry : ∀ ret v w, ¬probeSkipped r kind →
    Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) ret →
    Fetched base ret.machine (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    Nonempty (PeriodComputationEntry base sp conn kind.id (result kind.id + conn) clock w false r kind)
  update : ∀ ret v w computed (p : PeriodComputationEntry base sp conn kind.id (result kind.id + conn) clock w false r kind),
    ¬probeSkipped r kind →
    Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) ret →
    Fetched base ret.machine (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    PeriodComputationFetched base sp conn kind.id (result kind.id + conn) clock w computed false r kind p →
    ProbeUpdateGrants after base (probeDeadline r kind (r.space kind).lastSent) previous computed
  activeAdvance : ∀ ret v w computed (p : PeriodComputationEntry base sp conn kind.id (result kind.id + conn) clock w false r kind),
    ¬probeSkipped r kind →
    Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) ret →
    Fetched base ret.machine (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    PeriodComputationFetched base sp conn kind.id (result kind.id + conn) clock w computed false r kind p →
    ∀ updated, Fetched base computed (probeUpdateTrace base (probeDeadline r kind (r.space kind).lastSent) previous) updated →
    ProbeAdvanceGrants after base kind.id updated

def ProbeIterationFetched
    (base sp conn clock previous : Word) (s t : RAMMachine) (r : Recovery) (kind : Space)
    (entry : ProbeIterationEntry base sp conn clock previous s r kind) : Prop :=
  let candidate := probeDeadline r kind (r.space kind).lastSent
  let space := result kind.id + conn
  ∃ returned loaded gated,
    Fetched base s (lookupSetupTrace base sp true ++ [(atOffset base 146, none, none)]) entry.leaf.machine ∧
    SpaceRun entry.load entry.leaf (probeLookupTrace base sp) returned ∧
    Fetched base returned.machine (probeReadTrace base sp conn kind.id) loaded ∧
    Fetched base loaded (probeGateTrace base conn kind.id (r.space kind).inFlight) gated ∧
    gated.mem = (patchWord (patchWord s entry.scratch kind.id) entry.leaf.context.p.physical (result kind.id)).mem ∧
    ((probeSkipped r kind ∧ Fetched base gated (probeAdvanceTrace base) t ∧ t.mem = gated.mem) ∨
      (¬probeSkipped r kind ∧
        ∃ computed updated, ∃ p : PeriodComputationEntry base sp conn kind.id space clock gated false r kind,
        PeriodComputationFetched base sp conn kind.id space clock gated computed false r kind p ∧
        Fetched base computed (probeUpdateTrace base candidate previous) updated ∧
        Fetched base updated (probeAdvanceTrace base) t ∧ t.mem = computed.mem)) ∧
    t.regs.get? .PC = some (atOffset base (if (kind.id + 1).toNat < 3 then 138 else 236)) ∧
    t.regs.get? .x18 = some (kind.id + 1) ∧ t.regs.get? .x19 = some (earlier (flightDeadline r kind) previous) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def ProbeIterationExpected : Prop :=
  ∀ (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery) (kind : Space),
    s.regs.get? .PC = some (atOffset base 138) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some kind.id → s.regs.get? .x19 = some previous →
    ∀ entry : ProbeIterationEntry base sp conn clock previous s r kind,
    ∃ t, ProbeIterationFetched base sp conn clock previous s t r kind entry

end Quic.SetLossTimer.RFC9002.RISCV64
