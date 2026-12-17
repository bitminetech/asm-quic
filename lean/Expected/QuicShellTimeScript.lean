import Expected.QuicShellTimeImage
import Reference.QuicShellWait
import Reference.QuicShellClock

namespace Quic.ShellTime

inductive Query where
  | monotonic
  | wall
  | entropy (off size : Nat)
  | ppoll (fds : List Word) (sec ns : Nat)
  | poll (fds : List Word) (ms : Nat)
  | wsaPoll (fds : List Word) (ms : Nat)
  | sleep (ms : Nat)
  deriving DecidableEq

def clockQuery : ShellClock.Request → Query
  | .monotonic => .monotonic
  | .wall => .wall
  | .entropy off n => .entropy off n

def waitQuery : ShellWait.Request → Query
  | .monotonic => .monotonic
  | .ppoll fds sec ns => .ppoll fds sec ns
  | .poll fds ms => .poll fds ms
  | .wsaPoll fds ms => .wsaPoll fds ms
  | .sleep ms => .sleep ms

inductive Answer where
  | time (sample : Timespec)
  | word (value : Word)
  | counter (sample : ShellNow.Reading)
  | delivered (bytes : ShellClock.Bytes)
  | failure (code : Word)
  | unit

structure Command where
  query : Query
  answer : Answer

inductive Public where
  | time (sample : Timespec)
  | word (value : Word)
  | counter (sample : ShellNow.Reading)
  | delivered (count : Nat)
  | failure (code : Word)
  | unit

def Answer.expose : Answer → Public
  | .time t => .time t
  | .word v => .word v
  | .counter r => .counter r
  | .delivered bytes => .delivered bytes.length
  | .failure v => .failure v
  | .unit => .unit

def Command.expose (c : Command) := (c.query,c.answer.expose)

def Monotonic.answer {os} : Monotonic os → Answer
  | .linux sample _ => .time sample
  | .macos nanos => .word nanos
  | .windows sample _ => .counter sample
  | .error code _ => .failure code

def Wall.answer {os} : Wall os → Answer
  | .linux sample _ => .time sample
  | .macos nanos => .word nanos
  | .windows filetime _ => .word filetime
  | .error code _ => .failure code

def entropy {os n} : ShellClock.Random os n → List Command
  | .failed code _ => [⟨.entropy (32-n) n,.failure code⟩]
  | .complete bytes _ => [⟨.entropy (32-n) n,.delivered bytes⟩]
  | .partialRead bytes _ _ rest => ⟨.entropy (32-n) n,.delivered bytes⟩ :: entropy rest

def clockScript {os} (sample : ShellClock.Sample os) : List Command :=
  ⟨.monotonic,sample.mono.answer⟩ :: match sample.mono.read with
    | none => []
    | some _ => ⟨.wall,sample.wall.answer⟩ :: match sample.wall.read with
        | none => []
        | some _ => entropy sample.random

def pollScript (os : OS) (fds : List Word) (us : Nat) (reply : Word) : List Command :=
  (ShellWait.schedule os fds us reply).map fun q =>
    ⟨waitQuery q,match q with | .sleep _ => .unit | _ => .word reply⟩

def waitScript {os} (w : ShellWait.Resources) (sample : Monotonic os) (reply : Word) :
    List Command :=
  ⟨.monotonic,sample.answer⟩ :: match sample.read with
    | none => []
    | some now => pollScript os w.sockets (ShellWait.delay w.deadline now) reply

inductive Input : Routine → OS → Type where
  | clock {os} (sample : ShellClock.Sample os) : Input .clock os
  | wait {os} (w : ShellWait.Resources) (sample : Monotonic os) (reply : Word) : Input .wait os

variable {r : Routine} {os : OS}

def Input.script : Input r os → List Command
  | .clock sample => clockScript sample
  | .wait w sample reply => waitScript w sample reply

def Input.requests : Input r os → List Query
  | .clock sample => (ShellClock.requests sample).map clockQuery
  | .wait w sample reply => (ShellWait.requests w sample reply).map waitQuery

def Input.status : Input r os → Word
  | .clock sample => ShellClock.status sample
  | .wait w _ _ => (ShellWait.result w).1

def Input.published : Input r os → Option ShellClock.Tick
  | .clock sample => ShellClock.result sample
  | .wait .. => none

end Quic.ShellTime
