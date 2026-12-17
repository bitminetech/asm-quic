import Reference.QuicShellTime

namespace Quic.ShellWait
open Quic.ShellTime

structure Resources where
  sockets : List Word
  deadline : Word

def Permitted (os : OS) (w : Resources) :=
  w.sockets.length ≤ 4 ∧ w.sockets.Nodup ∧ ∀ fd ∈ w.sockets,
    if os = .windows then fd ≠ -1 else fd.toNat < 2^31

def delay (deadline now : Word) : Nat := min 60000000 (deadline.toNat - now.toNat)
def millis (us : Nat) : Nat := (us + 999) / 1000

inductive Request where
  | monotonic
  | ppoll (fds : List Word) (seconds nanos : Nat)
  | poll (fds : List Word) (ms : Nat)
  | wsaPoll (fds : List Word) (ms : Nat)
  | sleep (ms : Nat)
  deriving DecidableEq

def schedule (os : OS) (fds : List Word) (us : Nat) (reply : Word) : List Request :=
  match os with
  | .linux => [.ppoll fds (us / 1000000) (us % 1000000 * 1000)]
  | .macos => [.poll fds (millis us)]
  | .windows =>
    if fds.isEmpty then [.sleep (millis us)] else
      .wsaPoll fds (millis us) ::
        if reply.setWidth 32 = -1 then [.sleep (millis us)] else []

def requests {os} (w : Resources) (sample : Monotonic os) (reply : Word) : List Request :=
  .monotonic :: match sample.read with
    | none => []
    | some now => schedule os w.sockets (delay w.deadline now) reply

/-- A wakeup can be early. Polling never transfers any socket or datagram. -/
def result (w : Resources) : Word × Resources := (0,w)

end Quic.ShellWait
