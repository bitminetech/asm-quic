import Expected.QuicIdleResetRISCV64Branch

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def jumped (c : Invocation) (s : RAMMachine) (j : Nat) (dest : Word) (link : Bool) : RAMMachine :=
  let z := put (put s .nextPC (address c.base (4 * j + 4))) .nextPC dest
  put (if link then put z .x1 (address c.base (4 * j + 4)) else z) .PC dest

def JumpExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    ∀ j word imm (link : Bool),
    words[j]? = some (word,.JAL (imm,r (if link then 1 else 0))) →
    s.regs.get? .PC = some (address c.base (4 * j)) →
    let dest := address c.base (4 * j) + imm.signExtend 64
    Sail.BitVec.access dest 0 = 0#1 →
    Fetched s [(address c.base (4 * j),none,none)] (jumped c s j dest link) ∧
      Frame c (jumped c s j dest link)

end Quic.IdleReset.RISCV64
