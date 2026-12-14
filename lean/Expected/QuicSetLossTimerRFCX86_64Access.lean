import Expected.QuicSetLossTimerRFCX86_64Schedule

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def scratch (sp : Val) : List Val :=
  [sp - 56 - 8, sp - 56, sp - 56 + 8, sp - 56 + 16, sp - 32, sp - 24, sp - 16, sp - 8]

def reads (s : Cpu) (p : Val) : Prop :=
  p ∈ scratch s.regs.rsp ∨ p = s.regs.rsp ∨ p = s.regs.rsi ∨ p ∈ readSlots s.regs.rdi

def writes (s : Cpu) (p : Val) : Prop :=
  p ∈ scratch s.regs.rsp ∨ p = s.regs.rdi + lossTimerOffset

def inGrant (allow : Val → Prop) (access : Option (Val × Nat)) : Prop :=
  match access with
  | none => True
  | some (p,n) => n = 8 ∧ allow p

def Safe (read write : Val → Prop) (trace : List Event) : Prop :=
  ∀ e ∈ trace, inGrant read e.2.1 ∧ inGrant write e.2.2

def AccessExpected : Prop :=
  ∀ base s, Safe (reads s) (writes s) (timerSchedule base s)

end Quic.SetLossTimer.RFC9002.X86_64
