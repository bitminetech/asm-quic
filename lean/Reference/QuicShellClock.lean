import Reference.QuicShellTime

namespace Quic.ShellClock
open Quic.ShellTime

abbrev Bytes := List (BitVec 8)

structure Tick where
  now : Word
  unix : Word
  entropy : Bytes
  deriving DecidableEq

inductive Request where
  | monotonic
  | wall
  | entropy (offset length : Nat)
  deriving DecidableEq

/-- A failed request may have touched its destination. No bytes of the
    failed tick are published. Only successful prefixes contribute data. -/
inductive Random : OS → Nat → Type where
  | failed {os n} (code : Word)
      (error : match os with
        | .linux => code = 0 ∨ 2^64 - 4095 ≤ code.toNat
        | .macos => code.setWidth 32 = -1
        | .windows => code.setWidth 32 ≠ 0) : Random os n
  | complete {os n} (bytes : Bytes) (full : bytes.length = n) : Random os n
  | partialRead {n} (bytes : Bytes) (positive : 0 < bytes.length) (short : bytes.length < n)
      (rest : Random .linux (n - bytes.length)) : Random .linux n

def Random.data {os n} : Random os n → Option Bytes
  | .failed .. => none
  | .complete bytes _ => some bytes
  | .partialRead bytes _ _ rest => rest.data.map (bytes ++ ·)

def Random.requests {os n} (r : Random os n) : List Request :=
  .entropy (32-n) n :: match r with
    | .partialRead _ _ _ rest => rest.requests
    | _ => []

structure Sample (os : OS) where
  mono : Monotonic os
  wall : Wall os
  random : Random os 32

def requests {os} (sample : Sample os) : List Request :=
  .monotonic :: match sample.mono.read with
    | none => []
    | some _ => .wall :: match sample.wall.read with
        | none => []
        | some _ => sample.random.requests

def result {os} (sample : Sample os) : Option Tick := do
  return ⟨← sample.mono.read, ← sample.wall.read, ← sample.random.data⟩

def status {os} (sample : Sample os) : Word :=
  if (result sample).isSome then 0 else 9

end Quic.ShellClock
