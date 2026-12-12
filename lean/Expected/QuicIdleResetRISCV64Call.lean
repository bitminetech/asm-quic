import Expected.QuicIdleResetRISCV64Select

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event)

def waitWord (c : Invocation) : Word := idleWait (inputs c).localUs (inputs c).peerMs

def callTrace (c : Invocation) : List Event :=
  plain c 92 :: if waitWord c = 0 then [] else
    [(address c.base 96,none,some (slot c 4,8)), plain c 100,
      (address c.base 104,none,some (slot c 5,8)), plain c 108, plain c 112, plain c 116]

def callMemory (c : Invocation) (s : RAMMachine) : RAMMachine :=
  patchWord (patchWord s (c.physical (slot c 4)) (waitWord c)) (c.physical (slot c 5)) 2

structure CalleeArgs (c : Invocation) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (ptoBase c)
  ra : t.regs.get? .x1 = some (continuation c)
  sp : t.regs.get? .x2 = some (frameBase c)
  conn : t.regs.get? .x10 = some c.conn
  space : t.regs.get? .x11 = some (slot c 5)
  output : t.regs.get? .x12 = some (slot c 6)

def PrepareCallExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    s.regs.get? .PC = some (address c.base 92) →
    s.regs.get? .x2 = some (frameBase c) →
    s.regs.get? .x6 = some (waitWord c) →
    s.regs.get? .x10 = some c.conn →
    ∃ t, Fetched s (callTrace c) t ∧ Frame c t ∧
      if waitWord c = 0 then
        t.regs.get? .PC = some (address c.base 188) ∧
        t.regs.get? .x2 = some (frameBase c) ∧ t.mem = s.mem
      else CalleeArgs c t ∧ t.mem = (callMemory c s).mem

end Quic.IdleReset.RISCV64
