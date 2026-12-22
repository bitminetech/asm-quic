import Expected.QuicSendVNRISCV64Outcome
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.Action.Registered (InstructionEvent)

structure SuccessLog where
  setup : List Event
  enter : List Event
  rounds : List Quic.Random.RISCV64.Round
  leave : List Event
  finish : List Event

def DrawRun (p : Placement) (base : Address) (s : RAMMachine) (log : SuccessLog) (out : RAMMachine) :=
  ∃ t u, Quic.Random.RISCV64.Path (randomPC base) s log.enter t ∧ log.enter.length = 16 ∧
    (Quic.Random.RISCV64.model p (randomPC base) s).Runs t log.rounds u ∧ log.rounds.length = 1 ∧
    Quic.Random.RISCV64.Path (randomPC base) u log.leave out ∧ log.leave.length = 16

def Sent (p : Placement) (base : Address) (s t : RAMMachine) (log : SuccessLog) :=
  ∃ a b out, Path base t log.setup a ∧ log.setup.length ≤ 256 ∧
    DrawRun p base a log b ∧ Path base b log.finish out ∧ log.finish.length ≤ 528 ∧ Exit p s out

inductive ResultLog
  | declined (events : List Event)
  | accepted (sent : SuccessLog)

def Run (p : Placement) (base : Address) (s : RAMMachine) (start : List Event) (child : List InstructionEvent)
    (result : ResultLog) :=
  ∃ u, Offered p base s start child u ∧ start.length ≤ 32 ∧ child.length ≤ 128 ∧
    match result with
    | .declined events => ∃ out, Path base u events out ∧ events.length ≤ 16 ∧ Exit p s out
    | .accepted sent => Sent p base s u sent

def EqualAt (base : Address) :=
  ∀ p s t r q, Entry p base s r → Entry p base t q → Public p s t →
    ∃ start child result, Run p base s start child result ∧ Run p base t start child result

end Quic.SendVN.RISCV64
