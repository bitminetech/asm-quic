import Expected.QuicSetLossTimerRFCRISCV64AntiRole
import Expected.QuicSetLossTimerRFCRISCV64AntiFlight
import Expected.QuicSetLossTimerRFCRISCV64AntiAck
import Reference.QuicSetLossTimerRFC9002

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def needsFallback (i : Inputs) (previous : Word) : Prop :=
  previous = unset ∧ (i.recovery.space .application).inFlight = 0 ∧
    i.recovery.role = 0 ∧ i.recovery.confirmed = false ∧ i.largestHandshakeAck = unset

instance (i : Inputs) (previous : Word) : Decidable (needsFallback i previous) := by
  unfold needsFallback
  infer_instance

def antiGateTrace (base conn app previous : Word) (i : Inputs) : List Event :=
  antiFlightTrace base app previous ++
    if previous ≠ unset ∨ (i.recovery.space .application).inFlight ≠ 0 then [] else
      antiRoleTrace base conn i.recovery.role ++
        if i.recovery.role ≠ 0 ∨ i.recovery.confirmed = true then [] else antiAckTrace base conn

structure AntiGateAccess (mapping : LinuxMapping) (base conn app previous : Word)
    (i : Inputs) (s : RAMMachine) where
  flightStatus : Word
  flightMode : SATPMode
  roleStatus : Word
  roleMode : SATPMode
  flagsStatus : Word
  flagsMode : SATPMode
  ackStatus : Word
  ackMode : SATPMode
  flightVisible : mappedBytes mapping (app + 488) 8 = (i.recovery.space .application).inFlight
  roleVisible : mappedBytes mapping (conn + 16) 8 = i.recovery.role
  flagsVisible : mappedBytes mapping (conn + 72) 8 = i.recovery.flags
  ackVisible : mappedBytes mapping (conn + 856) 8 = i.largestHandshakeAck
  flight :
    let sentinel := registerAt s base 238 .x5 unset
    let previousGate := branchAt sentinel base 242 324 (decide (previous ≠ unset))
    let read := registerAt previousGate base 246 .x5 (mappedBytes mapping (app + 488) 8)
    SiteGrant mapping base s 236 ∧ BranchGrant mapping base sentinel 238 324 ∧
      (previous = unset → ReadGrant mapping base previousGate 242 246 (app + 488) flightStatus flightMode) ∧
      (previous = unset → BranchGrant mapping base read 246 324)
  role : ∀ t, previous = unset → (i.recovery.space .application).inFlight = 0 →
    Fetched base s (antiFlightTrace base app previous) t →
    let role := mappedBytes mapping (conn + 16) 8
    let flags := mappedBytes mapping (conn + 72) 8
    let read := registerAt t base 254 .x5 role
    let tested := branchAt read base 258 324 (decide (role ≠ 0))
    let loaded := registerAt tested base 262 .x5 flags
    let masked := registerAt loaded base 266 .x5 (flags &&& 8)
    ReadGrant mapping base t 250 254 (conn + 16) roleStatus roleMode ∧
      BranchGrant mapping base read 254 324 ∧
      (role = 0 → ReadGrant mapping base tested 258 262 (conn + 72) flagsStatus flagsMode) ∧
      (role = 0 → MaskGrant mapping base loaded 262) ∧
      (role = 0 → BranchGrant mapping base masked 266 324)
  ack : ∀ t u, previous = unset → (i.recovery.space .application).inFlight = 0 →
    i.recovery.role = 0 → i.recovery.confirmed = false →
    Fetched base s (antiFlightTrace base app previous) t →
    Fetched base t (antiRoleTrace base conn i.recovery.role) u →
    let read := registerAt u base 274 .x5 (mappedBytes mapping (conn + 856) 8)
    let sentinel := registerAt read base 276 .x6 unset
    ReadGrant mapping base u 270 274 (conn + 856) ackStatus ackMode ∧
      SiteGrant mapping base read 274 ∧ BranchGrant mapping base sentinel 276 324

def AntiGateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn app previous : Word) (i : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some (atOffset base 236) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 3 → s.regs.get? .x19 = some previous → s.regs.get? .x20 = some app →
    AntiGateAccess mapping base conn app previous i s →
    ∃ t, Fetched base s (antiGateTrace base conn app previous i) t ∧
      t.regs.get? .PC = some (atOffset base (if needsFallback i previous then 280 else 324)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = some 3 ∧ t.regs.get? .x19 = some previous ∧
      t.regs.get? .x20 = some app ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
