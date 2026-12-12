import Expected.QuicIdleResetX86_64Cap

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

def activeTrace (base stack clock : Word) (now idle : Word) (period : Option Word) : List Event :=
  [plain base 116, plain base 119] ++
  match period with
  | none => Timer.idle.clampTrace base
  | some p =>
    [(address base 121, some (stack+40,8), none), plain base 126, plain base 129, plain base 132] ++
    match checkedAdd p p with
    | none => Timer.idle.clampTrace base
    | some double =>
      [plain base 134, plain base 137] ++
      match checkedAdd double p with
      | none => Timer.idle.clampTrace base
      | some triple =>
        [(address base 139, some (stack+24,8), none), plain base 144, plain base 147,
          (address base 151, some (stack+8,8), none), (address base 156, some (clock,8), none), plain base 159] ++
        match checkedAdd (if triple.toNat < idle.toNat then idle else triple) now with
        | none => Timer.idle.clampTrace base
        | some sum => Timer.idle.capTrace base sum

def ActiveExpected : Prop :=
  ∀ base s clock idle period, s.rip = address base 116 → s.ms = none →
    memoryImage base s.mem = byteImage →
    (∀ i < byteImage.length, canonical (address base i) = true) →
    s.mem.readSize .q (s.regs.rsp+8) = clock →
    s.mem.readSize .q (s.regs.rsp+24) = idle → idle ≠ 0 →
    (s.regs.rax = 0 ↔ period.isSome) →
    (∀ p ∈ period, s.mem.readSize .q (s.regs.rsp+40) = p) →
    ∃ t, Fetched base s (activeTrace base s.regs.rsp clock (s.mem.readSize .q clock) idle period) t ∧
      t.rip = address base 183 ∧ t.regs.rax = checkedIdle (s.mem.readSize .q clock) idle period ∧
      (t.mem, t.ms, t.regs.rsp, Quic.PTOPeriodUncapped.X86_64.nonvolatile t,
        Quic.PTOPeriodUncapped.X86_64.ambient t) =
      (s.mem, s.ms, s.regs.rsp, Quic.PTOPeriodUncapped.X86_64.nonvolatile s,
        Quic.PTOPeriodUncapped.X86_64.ambient s)

end Quic.IdleReset.X86_64
