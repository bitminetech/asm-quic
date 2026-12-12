import Expected.QuicIdleResetX86_64

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

def plain (base : Word) (off : Nat) : Event := (address base off, none, none)

def convertTrace (base : Word) (ms : Word) : List Event :=
  ([32,42,45] ++ if maxMilliseconds < ms.toNat then [56] else [47,54]).map (plain base)

def chooseTrace (base : Word) (localUs : Word) : List Event :=
  ([63,66] ++ if localUs = 0 then [] else [68,71,75,78]).map (plain base)

def SelectExpected : Prop :=
  ∀ base s, s.rip = address base 32 → s.ms = none →
    memoryImage base s.mem = byteImage →
    (∀ off, off < byteImage.length → canonical (address base off) = true) →
    ∃ t, Fetched base s (convertTrace base s.regs.rax ++ chooseTrace base s.regs.rcx) t ∧
      t.rip = address base 82 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = idleWait s.regs.rcx s.regs.rax ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rdi = s.regs.rdi ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s

end Quic.IdleReset.X86_64
