import Expected.QuicSendVNARM64Outcome
import Expected.QuicRandomARM64Caller

namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.Action.Registered (InstructionEvent)

inductive TailLog
  | inlineCopy (events : List Event)
  | callCopy (before : List Event) (body : List Quic.Copy.ARM64.Event) (after : List Event)

def Ended (base : Address) (s t : State) (log : TailLog) :=
  ∃ out, Exit s out ∧ match log with
    | .inlineCopy events => Path base t events out ∧ events.length ≤ 320
    | .callCopy before body after => ∃ a b, Path base t before a ∧ before.length ≤ 192 ∧
        Quic.Copy.ARM64.Executes (copyPC base) body a b ∧ body.length ≤ 80 ∧
        Path base b after out ∧ after.length ≤ 32

structure SuccessLog where
  setup : List Event
  route : List Quic.Copy.ARM64.Event
  draw : List Event
  enter : List Event
  rounds : List Quic.Random.ARM64.Round
  leave : List Event
  finish : TailLog

def Sent (os : OS) (base : Address) (s t : State) (log : SuccessLog) :=
  ∃ a b c d,
    Path base t log.setup a ∧ log.setup.length ≤ 48 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.route a b ∧ log.route.length ≤ 80 ∧
    Path base b log.draw c ∧ log.draw.length ≤ 24 ∧
    Quic.Random.ARM64.CallRun (randomPC base) (disp os) c log.enter log.rounds log.leave d ∧
    log.rounds.length = 1 ∧ Ended base s d log.finish

inductive ResultLog
  | declined (events : List Event)
  | accepted (sent : SuccessLog)

def Run (os : OS) (base : Address) (s : State) (start : List Event) (child : List InstructionEvent)
    (result : ResultLog) :=
  ∃ u, Offered base s start child u ∧ start.length ≤ 48 ∧ child.length ≤ 128 ∧
    match result with
    | .declined events => ∃ out, Path base u events out ∧ events.length ≤ 20 ∧ Exit s out
    | .accepted sent => Sent os base s u sent

def EqualAt (os : OS) (base : Address) :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ start child result, Run os base s start child result ∧ Run os base t start child result

end Quic.SendVN.ARM64
