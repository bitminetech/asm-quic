import Expected.QuicIdleResetRISCV64Deadline

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

def pingTrace (c : Invocation) : List Event :=
  [(address c.base 204,some (slot c 3,8),none),
   (address c.base 208,some (c.keep,8),none), plain c 212] ++
  if (inputs c).keepAliveMs = 0 then [plain c 284] else
    thresholdTrace c 54 ++ [plain c 240] ++
    if maxMilliseconds < (inputs c).keepAliveMs.toNat then Timer.ping.clampTrace c else
      [244,248].map (plain c) ++ Timer.ping.sumTrace c ((inputs c).keepAliveMs * 1000)

def PingExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    s.regs.get? .PC = some (address c.base 204) →
    s.regs.get? .x2 = some (frameBase c) →
    mappedBytes (liveMap c s) (slot c 2) 8 = c.clock →
    mappedBytes (liveMap c s) (slot c 3) 8 = c.keep →
    ∃ t, Fetched s (pingTrace c) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base 288) ∧
      t.regs.get? .x5 = some (checkedPing (inputs c).clockUs (inputs c).keepAliveMs) ∧
      t.regs.get? .x2 = some (frameBase c) ∧ t.regs.get? .x13 = s.regs.get? .x13

end Quic.IdleReset.RISCV64
