import Expected.QuicIdleResetRISCV64Deadline

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

def floorPeriod (idle triple : Word) : Word :=
  if triple.toNat < idle.toNat then idle else triple

def activeTrace (c : Invocation) (pto : Option Word) : List Event :=
  [plain c 120] ++
  match pto with
  | none => Timer.idle.clampTrace c
  | some p =>
    [(address c.base 124,some (slot c 6,8),none),
     (address c.base 128,some (slot c 4,8),none), plain c 132, plain c 136] ++
    match checkedAdd p p with
    | none => Timer.idle.clampTrace c
    | some double =>
      [plain c 140, plain c 144] ++
      match checkedAdd double p with
      | none => Timer.idle.clampTrace c
      | some triple =>
        [plain c 148] ++ (if triple.toNat < (waitWord c).toNat then [plain c 152] else []) ++
          Timer.idle.sumTrace c (floorPeriod (waitWord c) triple)

def ActiveExpected : Prop :=
  ∀ c, Entry c → ∀ s (pto : Option Word), Frame c s →
    s.regs.get? .PC = some (address c.base 120) →
    s.regs.get? .x2 = some (frameBase c) →
    s.regs.get? .x10 = some (if pto.isSome then 0 else 2) →
    waitWord c ≠ 0 →
    (∀ p, pto = some p → mappedBytes (liveMap c s) (slot c 6) 8 = p) →
    mappedBytes (liveMap c s) (slot c 4) 8 = waitWord c →
    mappedBytes (liveMap c s) (slot c 2) 8 = c.clock →
    ∃ t, Fetched s (activeTrace c pto) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base 192) ∧
      t.regs.get? .x5 = some (checkedIdle (inputs c).clockUs (waitWord c) pto) ∧
      t.regs.get? .x2 = some (frameBase c)

def DisabledExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s → s.regs.get? .PC = some (address c.base 188) →
    ∃ t, Fetched s [plain c 188] t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base 192) ∧ t.regs.get? .x5 = some disabled ∧
      t.regs.get? .x2 = s.regs.get? .x2

end Quic.IdleReset.RISCV64
