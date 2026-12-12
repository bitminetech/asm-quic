import Expected.QuicIdleResetX86_64Cap

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

def timerFrame (s : Cpu) :=
  (s.mem, s.ms, s.regs.rsp, s.regs.rdi, s.regs.rdx, nonvolatile s, ambient s)

def pingTrace (base stack clock : Word) (now ms : Word) : List Event :=
  [202,205].map (plain base) ++
  if ms = 0 then [plain base 254] else
    [207,217,220].map (plain base) ++
    if maxMilliseconds < ms.toNat then Timer.ping.clampTrace base else
      [plain base 222, (address base 229, some (stack+8,8), none),
        (address base 234, some (clock,8), none), plain base 237] ++
      match checkedAdd (ms*1000) now with
      | none => Timer.ping.clampTrace base
      | some sum => Timer.ping.capTrace base sum

def PingExpected : Prop :=
  ∀ base s clock, s.rip = address base 202 → s.ms = none →
    memoryImage base s.mem = byteImage →
    (∀ i < byteImage.length, canonical (address base i) = true) →
    s.mem.readSize .q (s.regs.rsp+8) = clock →
    ∃ t, Fetched base s (pingTrace base s.regs.rsp clock (s.mem.readSize .q clock) s.regs.rax) t ∧
      t.rip = address base 261 ∧ t.regs.rax = checkedPing (s.mem.readSize .q clock) s.regs.rax ∧
      timerFrame t = timerFrame s

end Quic.IdleReset.X86_64
