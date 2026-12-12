import Expected.QuicIdleResetRISCV64Jump
import Expected.QuicIdleResetArithmetic

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

def plain (c : Invocation) (offset : Nat) : Event := (address c.base offset,none,none)

def convertedPeer (ms : Word) : Word :=
  if maxMilliseconds < ms.toNat then disabled else ms * 1000

def convertTrace (c : Invocation) (ms : Word) : List Event :=
  plain c 56 :: if maxMilliseconds < ms.toNat then [plain c 72] else [60,64,68].map (plain c)

def ConvertExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    s.regs.get? .PC = some (address c.base 56) →
    s.regs.get? .x6 = some (inputs c).peerMs →
    s.regs.get? .x7 = some thresholdWord →
    ∃ t, Fetched s (convertTrace c (inputs c).peerMs) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base 76) ∧
      t.regs.get? .x6 = some (convertedPeer (inputs c).peerMs) ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x6 → reg ≠ .x7 →
        t.regs.get? reg = s.regs.get? reg

def chooseTrace (c : Invocation) (locWord : Word) (peer : Word) : List Event :=
  plain c 76 :: if locWord = 0 then [] else
    plain c 80 :: if peer = 0 then [plain c 88] else
      plain c 84 :: if peer.toNat ≤ locWord.toNat then [] else [plain c 88]

def ChooseExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    s.regs.get? .PC = some (address c.base 76) →
    s.regs.get? .x5 = some (inputs c).localUs →
    s.regs.get? .x6 = some (convertedPeer (inputs c).peerMs) →
    ∃ t, Fetched s (chooseTrace c (inputs c).localUs (convertedPeer (inputs c).peerMs)) t ∧
      Frame c t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (address c.base 92) ∧
      t.regs.get? .x6 = some (idleWait (inputs c).localUs (inputs c).peerMs) ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x6 → t.regs.get? reg = s.regs.get? reg

end Quic.IdleReset.RISCV64
