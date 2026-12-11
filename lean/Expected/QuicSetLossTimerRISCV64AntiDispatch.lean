import Expected.QuicSetLossTimerRISCV64AntiFinish
import Expected.QuicSetLossTimerRISCV64ProbeScan

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

abbrev needsFallback (r : Recovery) (previous : Word) : Prop :=
  previous = unset ∧ r.role = 0 ∧ r.confirmed = false

def postProbeDeadline (r : Recovery) (previous : Word) : Word :=
  if needsFallback r previous then probeDeadline r .initial r.now else previous

def AntiGateGrants (mapping : LinuxMapping) (base conn previous : Word) (s : RAMMachine)
    (r : Recovery) (roleStatus flagStatus : Word) (roleMode flagMode : SATPMode) : Prop :=
  let role := mappedBytes mapping (conn + 16) 8
  let flags := mappedBytes mapping (conn + 72) 8
  let sentinel := registerAt s base 172 .x5 unset
  let afterPrevious := branchAt sentinel base 176 240 (decide (previous ≠ unset))
  let roleRead := registerAt afterPrevious base 180 .x5 role
  let afterRole := branchAt roleRead base 184 240 (decide (role ≠ 0))
  let flagRead := registerAt afterRole base 188 .x5 flags
  let flagMask := registerAt flagRead base 192 .x5 (flags &&& 8)
  role = r.role ∧ flags = r.flags ∧
  SiteGrant mapping base s 170 ∧
  BranchGrant mapping base sentinel 172 240 ∧
  (previous = unset → ReadGrant mapping base afterPrevious 176 180 (conn + 16) roleStatus roleMode) ∧
  (previous = unset → BranchGrant mapping base roleRead 180 240) ∧
  (previous = unset → role = 0 → ReadGrant mapping base afterRole 184 188 (conn + 72) flagStatus flagMode) ∧
  (previous = unset → role = 0 → MaskGrant mapping base flagRead 188) ∧
  (previous = unset → role = 0 → BranchGrant mapping base flagMask 192 240)

structure AntiDispatchEntry (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery) where
  mapping : LinuxMapping
  roleStatus : Word
  flagStatus : Word
  roleMode : SATPMode
  flagMode : SATPMode
  gate : AntiGateGrants mapping base conn previous s r roleStatus flagStatus roleMode flagMode
  computation : ∀ gated, needsFallback r previous →
    Fetched base s (antiGateTrace base conn previous r.role) gated →
    ∃ space, gated.regs.get? .x20 = some space ∧
      Nonempty (PeriodComputationEntry base sp conn 3 space clock gated true r .initial)
  finish : ∀ gated computed space
    (entry : PeriodComputationEntry base sp conn 3 space clock gated true r .initial),
    PeriodComputationFetched base sp conn 3 space clock gated computed true r .initial entry →
    SiteGrant mapping base computed 238

def AntiDispatchFetched (base sp conn clock previous : Word) (s t : RAMMachine) (r : Recovery) : Prop :=
  ∃ gated, Fetched base s (antiGateTrace base conn previous r.role) gated ∧ gated.mem = s.mem ∧
    ((¬needsFallback r previous ∧ t = gated) ∨
      (needsFallback r previous ∧ ∃ space computed,
        ∃ p : PeriodComputationEntry base sp conn 3 space clock gated true r .initial,
        PeriodComputationFetched base sp conn 3 space clock gated computed true r .initial p ∧
        Fetched base computed [(atOffset base 238, none, none)] t ∧ t.mem = computed.mem)) ∧
    t.regs.get? .PC = some (atOffset base 240) ∧
    t.regs.get? .x19 = some (postProbeDeadline r previous) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def AntiDispatchExpected : Prop :=
  ∀ (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery),
    s.regs.get? .PC = some (atOffset base 170) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 3 → s.regs.get? .x19 = some previous →
    AntiDispatchEntry base sp conn clock previous s r →
    ∃ t, AntiDispatchFetched base sp conn clock previous s t r

end Quic.SetLossTimer.RISCV64
