import Reference.QuicShellNow

/- Synchronous time providers. See docs/formal/shell-time.md. -/
namespace Quic.ShellTime

abbrev Word := BitVec 64

inductive OS where
  | linux | macos | windows
  deriving DecidableEq

structure Timespec where
  seconds : Word
  nanos : Fin 1000000000

def Timespec.micros (t : Timespec) : Nat :=
  t.seconds.toNat * 1000000 + t.nanos.val / 1000

inductive Monotonic : OS → Type where
  | linux (sample : Timespec) (fits : sample.micros < 2^64) : Monotonic .linux
  | macos (nanos : Word) : Monotonic .macos
  | windows (sample : ShellNow.Reading) (valid : ShellNow.Valid sample) : Monotonic .windows
  | error (errno : Word) (negative : 2^64 - 4095 ≤ errno.toNat) : Monotonic .linux

def Monotonic.read {os} : Monotonic os → Option Word
  | .linux sample _ => some (BitVec.ofNat 64 sample.micros)
  | .macos nanos => if nanos = 0 then none else some (BitVec.ofNat 64 (nanos.toNat / 1000))
  | .windows sample _ => some (ShellNow.result sample)
  | .error .. => none

def epoch : Nat := 116444736000000000

inductive Wall : OS → Type where
  | linux (sample : Timespec) (nonnegative : sample.seconds.toNat < 2^63) : Wall .linux
  | macos (nanos : Word) : Wall .macos
  | windows (filetime : Word) (modern : epoch ≤ filetime.toNat) : Wall .windows
  | error (errno : Word) (negative : 2^64 - 4095 ≤ errno.toNat) : Wall .linux

def Wall.read {os} : Wall os → Option Word
  | .linux sample _ => some sample.seconds
  | .macos nanos => if nanos = 0 then none else some (BitVec.ofNat 64 (nanos.toNat / 1000000000))
  | .windows filetime _ => some (BitVec.ofNat 64 ((filetime.toNat - epoch) / 10000000))
  | .error .. => none

end Quic.ShellTime
