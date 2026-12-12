import Expected.QuicIdleResetRISCV64Leaf

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

inductive Timer where
  | idle | ping

def Timer.start : Timer → Nat
  | .idle => 39
  | .ping => 63

def Timer.point (timer : Timer) (i : Nat) : Nat := 4 * (timer.start + i)

def Timer.clampTrace (c : Invocation) (timer : Timer) : List Event :=
  [6,7].map (fun i => plain c (timer.point i))

def Timer.sumTrace (c : Invocation) (timer : Timer) (interval : Word) : List Event :=
  [(address c.base (timer.point 0), some (slot c 2,8), none),
    (address c.base (timer.point 1), some (c.clock,8), none),
    plain c (timer.point 2), plain c (timer.point 3)] ++
  match checkedAdd interval (inputs c).clockUs with
  | none => timer.clampTrace c
  | some total =>
    [4,5].map (fun i => plain c (timer.point i)) ++
      if total = disabled then timer.clampTrace c else []

def ClampExpected : Prop :=
  ∀ c, Entry c → ∀ s (timer : Timer), Frame c s →
    s.regs.get? .PC = some (address c.base (timer.point 6)) →
    ∃ t, Fetched s (timer.clampTrace c) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base (timer.point 9)) ∧
      t.regs.get? .x5 = some finite ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → t.regs.get? reg = s.regs.get? reg

def SumExpected : Prop :=
  ∀ c, Entry c → ∀ s (timer : Timer) interval, Frame c s →
    s.regs.get? .PC = some (address c.base (timer.point 0)) →
    s.regs.get? .x2 = some (frameBase c) →
    s.regs.get? .x5 = some interval →
    mappedBytes (liveMap c s) (slot c 2) 8 = c.clock →
    ∃ t, Fetched s (timer.sumTrace c interval) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base (timer.point 9)) ∧
      t.regs.get? .x5 = some (reserveDisabled (checkedAdd interval (inputs c).clockUs)) ∧
      t.regs.get? .x2 = some (frameBase c) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x13 = s.regs.get? .x13

end Quic.IdleReset.RISCV64
