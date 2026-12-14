import Expected.QuicSetLossTimerRFCRISCV64AntiGate
import Expected.QuicSetLossTimerRFCRISCV64AntiFinish
import Expected.QuicSetLossTimerRFCRISCV64ProbeScan

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def postProbeDeadline (i : Inputs) (previous : Word) : Word :=
  if needsFallback i previous then probeDeadline i.recovery .initial i.recovery.now else previous

structure AntiDispatchEntry (base sp conn clock app previous : Word) (s : RAMMachine) (i : Inputs) where
  mapping : LinuxMapping
  gate : AntiGateAccess mapping base conn app previous i s
  computation : ∀ gated, needsFallback i previous →
    Fetched base s (antiGateTrace base conn app previous i) gated →
    ∃ space, gated.regs.get? .x20 = some space ∧
      Nonempty (PeriodComputationEntry base sp conn 3 space clock gated true i.recovery .initial)
  finish : ∀ gated computed space
    (entry : PeriodComputationEntry base sp conn 3 space clock gated true i.recovery .initial),
    needsFallback i previous → Fetched base s (antiGateTrace base conn app previous i) gated →
    PeriodComputationFetched base sp conn 3 space clock gated computed true i.recovery .initial entry →
    SiteGrant mapping base computed 322

def AntiDispatchFetched (base sp conn clock app previous : Word) (s t : RAMMachine) (i : Inputs) : Prop :=
  ∃ gated, Fetched base s (antiGateTrace base conn app previous i) gated ∧ gated.mem = s.mem ∧
    ((¬needsFallback i previous ∧ t = gated) ∨
      (needsFallback i previous ∧ ∃ space computed,
        ∃ p : PeriodComputationEntry base sp conn 3 space clock gated true i.recovery .initial,
        PeriodComputationFetched base sp conn 3 space clock gated computed true i.recovery .initial p ∧
        Fetched base computed [(atOffset base 322, none, none)] t ∧ t.mem = computed.mem)) ∧
    t.regs.get? .PC = some (atOffset base 324) ∧
    t.regs.get? .x19 = some (postProbeDeadline i previous) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def AntiDispatchExpected : Prop :=
  ∀ (base sp conn clock app previous : Word) (s : RAMMachine) (i : Inputs),
    s.regs.get? .PC = some (atOffset base 236) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 3 → s.regs.get? .x19 = some previous → s.regs.get? .x20 = some app →
    AntiDispatchEntry base sp conn clock app previous s i →
    ∃ t, AntiDispatchFetched base sp conn clock app previous s t i

end Quic.SetLossTimer.RFC9002.RISCV64
