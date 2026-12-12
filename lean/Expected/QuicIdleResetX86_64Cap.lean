import Expected.QuicIdleResetX86_64Deadline

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

inductive Timer where
  | idle | ping

def Timer.comparePC : Timer → Nat
  | .idle => 161
  | .ping => 239

def Timer.clampPC : Timer → Nat
  | .idle => 167
  | .ping => 245

def Timer.disabledPC : Timer → Nat
  | .idle => 176
  | .ping => 254

def Timer.nextPC : Timer → Nat
  | .idle => 183
  | .ping => 261

def Timer.clampTrace (timer : Timer) (base : Word) : List Event :=
  [plain base timer.clampPC, plain base (timer.clampPC+7)]

def Timer.capTrace (timer : Timer) (base : Word) (sum : Word) : List Event :=
  [plain base timer.comparePC, plain base (timer.comparePC+4)] ++
    if sum = disabled then timer.clampTrace base else []

def ClampExpected : Prop :=
  ∀ timer : Timer, ∀ base s, s.rip = address base timer.clampPC → s.ms = none →
    memoryImage base s.mem = byteImage → canonical (address base timer.nextPC) = true →
    ∃ t, Fetched base s (timer.clampTrace base) t ∧ t.rip = address base timer.nextPC ∧
      t.regs.rax = finite ∧ mathFrame t = mathFrame s

def CapExpected : Prop :=
  ∀ timer : Timer, ∀ base s, s.rip = address base timer.comparePC → s.ms = none →
    memoryImage base s.mem = byteImage → canonical (address base timer.nextPC) = true →
    ∃ t, Fetched base s (timer.capTrace base s.regs.rax) t ∧ t.rip = address base timer.nextPC ∧
      t.regs.rax = reserveDisabled (some s.regs.rax) ∧ mathFrame t = mathFrame s

def DisabledExpected : Prop :=
  ∀ timer : Timer, ∀ base s, s.rip = address base timer.disabledPC → s.ms = none →
    memoryImage base s.mem = byteImage →
    ∃ t, Fetched base s [plain base timer.disabledPC] t ∧ t.rip = address base timer.nextPC ∧
      t.regs.rax = disabled ∧ mathFrame t = mathFrame s

end Quic.IdleReset.X86_64
