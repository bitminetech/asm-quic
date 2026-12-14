import Expected.QuicSetLossTimerRFCRISCV64LossIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

structure LossIterationEntry (base sp conn index previous candidate : Word)
    (s : RAMMachine) where
  before : LinuxMapping
  after : LinuxMapping
  scratch : Word
  load : Load .linuxRV
  leaf : Quic.Space.RISCV64.State
  scratchStatus : Word
  deadlineStatus : Word
  scratchMode : SATPMode
  deadlineMode : SATPMode
  move : SiteGrant before base s 20
  spill : SiteGrant before base (lookupMoved base false s index) 22
  input : SiteGrant before base (lookupSaved base false s index scratch) 24
  output : SiteGrant before base (lookupInput base false s index sp scratch) 26
  scratchRAM : OrdinaryWordWrite (stageAt (lookupMoved base false s index) base 24) (sp + 48) scratch
  aligned : (sp + 48).toNat % 8 = 0
  callGrant : LookupCallGrant before base false (lookupPrepared base false s index sp scratch)
  entry : load.actualEntry = base - 5008
  call : load.actualCall = atOffset base 28
  leafAt : leaf.machine = afterCall base (lookupPrepared base false s index sp scratch) (lookupCallIndex false)
  platform : LookupPlatform load leaf
  inputMap : Projects leaf.context.mapping leaf.machine (sp + 48) scratch
  candidateVisible : mappedBytes after (result index + conn + 56) 8 = candidate
  continuation :
    ∀ returned, Quic.Space.RISCV64.registered.fetched load leaf (lossIterationLeafTrace base sp) returned →
      LossContinuationGrants after base sp conn index previous leaf.context.p.physical returned.machine scratchStatus deadlineStatus
        scratchMode deadlineMode

def LossIterationFetched (base sp conn index previous candidate : Word) (s t : RAMMachine)
    (entry : LossIterationEntry base sp conn index previous candidate s) : Prop :=
  ∃ returned,
    Fetched base s (lookupSetupTrace base sp false ++ [(atOffset base 28, none, none)]) entry.leaf.machine ∧
    SpaceRun entry.load entry.leaf (lossIterationLeafTrace base sp) returned ∧
    Fetched base returned.machine ([(atOffset base 32, some (sp + 56, 8), none),
      (atOffset base 34, none, none), (atOffset base 36, some (result index + conn + 56, 8), none)] ++
      lossSelectTrace base candidate previous) t ∧
    t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 20 else 54)) ∧
    t.regs.get? .x19 = some (earlier candidate previous) ∧ t.regs.get? .x18 = some (index + 1) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧
    t.mem = (patchWord (patchWord s entry.scratch index) entry.leaf.context.p.physical (result index)).mem

def LossScanExpected : Prop :=
  ∀ (base sp conn : Word) (recovery : Recovery) (s : RAMMachine),
    let first := (recovery.space .initial).lossTime
    let second := (recovery.space .handshake).lossTime
    let third := (recovery.space .application).lossTime
    let minimum := earlier second first
    s.regs.get? .PC = some (atOffset base 20) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 0 → s.regs.get? .x19 = some unset →
    ∀ start : LossIterationEntry base sp conn 0 unset first s,
    (∀ u, LossIterationFetched base sp conn 0 unset first s u start →
      Nonempty (LossIterationEntry base sp conn 1 first second u)) →
    (∀ u v (next : LossIterationEntry base sp conn 1 first second u),
      LossIterationFetched base sp conn 0 unset first s u start →
      LossIterationFetched base sp conn 1 first second u v next →
      Nonempty (LossIterationEntry base sp conn 2 minimum third v)) →
    ∃ u v t, ∃ next : LossIterationEntry base sp conn 1 first second u,
      ∃ last : LossIterationEntry base sp conn 2 minimum third v,
      LossIterationFetched base sp conn 0 unset first s u start ∧
      LossIterationFetched base sp conn 1 first second u v next ∧
      LossIterationFetched base sp conn 2 minimum third v t last ∧
      t.regs.get? .PC = some (atOffset base 54) ∧
      t.regs.get? .x19 = some (earlier third minimum) ∧
      t.regs.get? .x18 = some 3 ∧ t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

end Quic.SetLossTimer.RFC9002.RISCV64
