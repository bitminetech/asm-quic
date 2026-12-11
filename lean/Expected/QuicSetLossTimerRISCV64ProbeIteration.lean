import Expected.QuicSetLossTimerRISCV64LookupRun
import Expected.QuicSetLossTimerRISCV64ProbeRead
import Expected.QuicSetLossTimerRISCV64ProbeGate
import Expected.QuicSetLossTimerRISCV64ProbePeriod
import Expected.QuicSetLossTimerRISCV64ProbeAdvance

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

abbrev probeSkipped (r : Recovery) (kind : Space) : Prop :=
  (r.space kind).inFlight = 0 ∨ (kind = .application ∧ r.confirmed = false)

def probeLookupTrace (base sp : Word) :=
  trace .linuxRV ⟨base - 4224, sp + 48, sp + 56, sp, atOffset base 84⟩

def probeReadTrace (base sp conn index : Word) : List Quic.PTOPeriod.Event :=
  [(atOffset base 84, some (sp + 56, 8), none), (atOffset base 86, none, none), (atOffset base 88, none, none),
    (atOffset base 90, some (result index + conn + 488, 8), none)]

def probeUpdateTrace (base candidate previous : Word) : List Quic.PTOPeriod.Event :=
  [(atOffset base 156, none, none)] ++
    if candidate.toNat < previous.toNat then [(atOffset base 160, none, none)] else []

def ProbeReadGrants (mapping : LinuxMapping) (base sp conn index : Word) (s : RAMMachine)
    (scratchStatus flightStatus : Word) (scratchMode flightMode : SATPMode) : Prop :=
  let offset := result index
  let readResult := registerAt s base 86 .x10 offset
  let space := offset + conn
  let added := registerAt readResult base 88 .x10 space
  let addressed := registerAt added base 90 .x20 space
  mappedBytes mapping (sp + 56) 8 = offset ∧
  ReadGrant mapping base s 84 86 (sp + 56) scratchStatus scratchMode ∧
  SiteGrant mapping base readResult 86 ∧ SiteGrant mapping base added 88 ∧
  ReadGrant mapping base addressed 90 94 (space + 488) flightStatus flightMode

def ProbeGateGrants (mapping : LinuxMapping) (base conn index flight : Word) (s : RAMMachine)
    (flagsStatus : Word) (flagsMode : SATPMode) : Prop :=
  let flags := mappedBytes mapping (conn + 72) 8
  let flightTest := branchAt s base 98 162 (decide (flight = 0))
  let appConst := registerAt flightTest base 100 .x6 2
  let appTest := branchAt appConst base 104 116 (decide (index ≠ 2))
  let flagRead := registerAt appTest base 108 .x5 flags
  let flagMask := registerAt flagRead base 112 .x5 (flags &&& 8)
  BranchGrant mapping base s 94 162 ∧
  (flight ≠ 0 → SiteGrant mapping base flightTest 98) ∧
  (flight ≠ 0 → BranchGrant mapping base appConst 100 116) ∧
  (flight ≠ 0 → index = 2 → ReadGrant mapping base appTest 104 108 (conn + 72) flagsStatus flagsMode) ∧
  (flight ≠ 0 → index = 2 → MaskGrant mapping base flagRead 108) ∧
  (flight ≠ 0 → index = 2 → BranchGrant mapping base flagMask 112 162)

def ProbeUpdateGrants (mapping : LinuxMapping) (base candidate previous : Word) (s : RAMMachine) : Prop :=
  BranchGrant mapping base s 156 162 ∧ (candidate.toNat < previous.toNat →
    SiteGrant mapping base (branchAt s base 160 162 (decide (previous.toNat ≤ candidate.toNat))) 160)

def ProbeAdvanceGrants (mapping : LinuxMapping) (base index : Word) (s : RAMMachine) : Prop :=
  let incremented := registerAt s base 164 .x18 (index + 1)
  let compared := registerAt incremented base 166 .x5 3
  SiteGrant mapping base s 162 ∧ SiteGrant mapping base incremented 164 ∧ BranchGrant mapping base compared 166 72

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
  move : SiteGrant before base s 72
  spill : SiteGrant before base (lookupMoved base true s kind.id) 74
  input : SiteGrant before base (lookupSaved base true s kind.id scratch) 76
  output : SiteGrant before base (lookupInput base true s kind.id sp scratch) 78
  scratchRAM : OrdinaryWordWrite (stageAt (lookupMoved base true s kind.id) base 76) (sp + 48) scratch
  aligned : (sp + 48).toNat % 8 = 0
  callGrant : LookupCallGrant before base true (lookupPrepared base true s kind.id sp scratch)
  entry : load.actualEntry = base - 4224
  call : load.actualCall = atOffset base 80
  leafAt : leaf.machine = afterCall base (lookupPrepared base true s kind.id sp scratch) (lookupCallIndex true)
  leafEntry : Quic.Space.RISCV64.Entry load leaf
  inputVisible : mappedBytes leaf.context.mapping (sp + 48) 8 = kind.id
  flightVisible : mappedBytes after (result kind.id + conn + 488) 8 = (r.space kind).inFlight
  flagsVisible : mappedBytes after (conn + 72) 8 = r.flags
  reads : ∀ u, Quic.Space.RISCV64.registered.fetched load leaf (probeLookupTrace base sp) u →
    ProbeReadGrants after base sp conn kind.id u.machine scratchStatus flightStatus scratchMode flightMode
  gate : ∀ u v, Fetched base u (probeReadTrace base sp conn kind.id) v →
    ProbeGateGrants after base conn kind.id (r.space kind).inFlight v flagsStatus flagsMode
  inactiveAdvance : ∀ u v w, probeSkipped r kind →
    Fetched base u (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    ProbeAdvanceGrants after base kind.id w
  periodEntry : ∀ u v w, ¬probeSkipped r kind →
    Fetched base u (probeReadTrace base sp conn kind.id) v →
    Fetched base v (probeGateTrace base conn kind.id (r.space kind).inFlight) w →
    Nonempty (PeriodComputationEntry base sp conn kind.id (result kind.id + conn) clock w false r kind)
  update : ∀ u v (p : PeriodComputationEntry base sp conn kind.id (result kind.id + conn) clock u false r kind),
    PeriodComputationFetched base sp conn kind.id (result kind.id + conn) clock u v false r kind p →
    ProbeUpdateGrants after base (probeDeadline r kind (r.space kind).lastSent) previous v
  activeAdvance : ∀ u v,
    Fetched base u (probeUpdateTrace base (probeDeadline r kind (r.space kind).lastSent) previous) v →
    ProbeAdvanceGrants after base kind.id v

def ProbeIterationFetched
    (base sp conn clock previous : Word) (s t : RAMMachine) (r : Recovery) (kind : Space)
    (entry : ProbeIterationEntry base sp conn clock previous s r kind) : Prop :=
  let candidate := probeDeadline r kind (r.space kind).lastSent
  let space := result kind.id + conn
  ∃ returned loaded gated,
    Fetched base s (lookupSetupTrace base sp true ++ [(atOffset base 80, none, none)]) entry.leaf.machine ∧
    Quic.Space.RISCV64.registered.fetched entry.load entry.leaf (probeLookupTrace base sp) returned ∧
    Fetched base returned.machine (probeReadTrace base sp conn kind.id) loaded ∧
    Fetched base loaded (probeGateTrace base conn kind.id (r.space kind).inFlight) gated ∧
    gated.mem = (patchWord (patchWord s entry.scratch kind.id) entry.leaf.context.p.physical (result kind.id)).mem ∧
    ((probeSkipped r kind ∧ Fetched base gated (probeAdvanceTrace base) t ∧ t.mem = gated.mem) ∨
      (¬probeSkipped r kind ∧
        ∃ computed updated, ∃ p : PeriodComputationEntry base sp conn kind.id space clock gated false r kind,
        PeriodComputationFetched base sp conn kind.id space clock gated computed false r kind p ∧
        Fetched base computed (probeUpdateTrace base candidate previous) updated ∧
        Fetched base updated (probeAdvanceTrace base) t ∧ t.mem = computed.mem)) ∧
    t.regs.get? .PC = some (atOffset base (if (kind.id + 1).toNat < 3 then 72 else 170)) ∧
    t.regs.get? .x18 = some (kind.id + 1) ∧ t.regs.get? .x19 = some (earlier (flightDeadline r kind) previous) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def ProbeIterationExpected : Prop :=
  ∀ (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery) (kind : Space),
    s.regs.get? .PC = some (atOffset base 72) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some kind.id → s.regs.get? .x19 = some previous →
    ∀ entry : ProbeIterationEntry base sp conn clock previous s r kind,
    ∃ t, ProbeIterationFetched base sp conn clock previous s t r kind entry

end Quic.SetLossTimer.RISCV64
