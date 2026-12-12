import Expected.QuicIdleResetX86_64Call

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

def mathFrame (s : Cpu) :=
  (s.mem, s.ms, s.regs.rsp, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx,
    s.regs.r8, nonvolatile s, ambient s)

inductive AddStage where
  | double | triple | idleDeadline | pingDeadline

def AddStage.pc : AddStage → Nat
  | .double => 129
  | .triple => 134
  | .idleDeadline => 156
  | .pingDeadline => 234

def AddStage.failure : AddStage → Nat
  | .pingDeadline => 245
  | _ => 167

def AddStage.memory : AddStage → Bool
  | .idleDeadline | .pingDeadline => true
  | _ => false

def AddStage.rhs (a : AddStage) (s : Cpu) : Word :=
  if a.memory then s.mem.readSize .q s.regs.rsi else s.regs.r8

def AddStage.trace (a : AddStage) (base : Word) (s : Cpu) : List Event :=
  [(address base a.pc, if a.memory then some (s.regs.rsi, 8) else none, none),
    plain base (a.pc+3)]

def AddExpected : Prop :=
  ∀ a : AddStage, ∀ base s, s.rip = address base a.pc → s.ms = none →
    memoryImage base s.mem = byteImage → canonical (address base a.failure) = true →
    ∃ t, Fetched base s (a.trace base s) t ∧
      t.rip = address base (if checkedAdd s.regs.rax (a.rhs s) = none then a.failure else a.pc+5) ∧
      t.regs.rax = s.regs.rax + a.rhs s ∧ mathFrame t = mathFrame s

end Quic.IdleReset.X86_64
