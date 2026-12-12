import Expected.QuicIdleResetRISCV64Ping

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize)

def idleLocation (c : Invocation) : Word := c.conn + idleOffset
def pingLocation (c : Invocation) : Word := c.conn + pingOffset

def finishTrace (c : Invocation) : List Event :=
  [(address c.base 192,some (slot c 1,8),none), plain c 196,
    (address c.base 200,none,some (idleLocation c,8))] ++ pingTrace c ++
  [(address c.base 288,none,some (pingLocation c,8)), plain c 292,
    (address c.base 296,some (slot c 0,8),none), plain c 300, plain c 304]

def timerMemory (c : Invocation) (s : RAMMachine) (idle ping : Word) : RAMMachine :=
  patchWord (patchWord s (c.physical (idleLocation c)) idle) (c.physical (pingLocation c)) ping

def Saved (c : Invocation) (s : RAMMachine) : Prop :=
  ∀ a v, (a,v) ∈ firstWords c → mappedBytes (liveMap c s) a 8 = v

def FinishExpected : Prop :=
  ∀ c, Entry c → extent c.conn connectionSize → apart c.conn connectionSize (frameBase c) 64 →
    ∀ s idle, Frame c s → s.regs.get? .PC = some (address c.base 192) →
    s.regs.get? .x2 = some (frameBase c) → s.regs.get? .x5 = some idle → Saved c s →
    ∃ t, Fetched s (finishTrace c) t ∧ Frame c t ∧
      t.mem = (timerMemory c s idle (checkedPing (inputs c).clockUs (inputs c).keepAliveMs)).mem ∧
      t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some 0

end Quic.IdleReset.RISCV64
