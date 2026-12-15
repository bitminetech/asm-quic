import Expected.QuicSetLossTimerRFCBaseline
import Expected.QuicSetLossTimerRFCX86_64Return
import Expected.QuicSetLossTimerRFCX86_64Access

namespace Quic.SetLossTimer.RFC9002.X86_64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (ambient)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Invocation (os : OS) where
  load : Load os.profile
  cpu : Cpu
  buffers : BufferLease cpu.regs.rdi cpu.regs.rsi
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

structure Admitted (a : Invocation os) : Prop where
  layout : Geometry a.load a.cpu.regs.rsp a.cpu.regs.rdi a.cpu.regs.rsi
  bound : Binding a.load a.cpu.mem.read a.executable
  link : a.cpu.mem.readSize .q a.cpu.regs.rsp = a.load.ret
  initial : ExecutionEntry a.load.base a.cpu a.readable a.writable a.executable
  read : ∀ p, reads a.cpu p → ∀ i < 8, a.readable (p + BitVec.ofNat 64 i)
  write : ∀ p, writes a.cpu p → ∀ i < 8, a.writable (p + BitVec.ofNat 64 i)

def SameInputs (a b : Invocation os) : Prop :=
  originalInputs a.cpu = originalInputs b.cpu ∧ a.load.base = b.load.base ∧
  a.cpu.regs.rsp = b.cpu.regs.rsp ∧ a.cpu.regs.rdi = b.cpu.regs.rdi ∧ a.cpu.regs.rsi = b.cpu.regs.rsi ∧
  ∀ p ∈ a.cpu.regs.rsi :: readSlots a.cpu.regs.rdi, a.cpu.mem.readSize .q p = b.cpu.mem.readSize .q p

def Output (a : Invocation os) (t : Cpu) (v : Val) : Prop :=
  let timer := a.cpu.regs.rdi + lossTimerOffset
  t.mem.readSize .q timer = v ∧
  (∀ addr, apart addr 1 (timerStack a.cpu) 64 → apart addr 1 timer 8 → t.mem.read addr = a.cpu.mem.read addr) ∧
  ∃ m : Mem, t.mem = m.writeSize .q timer v ∧
    ∀ addr, apart addr 1 (timerStack a.cpu) 64 → m.read addr = a.cpu.mem.read addr

def Abi (a : Invocation os) (t : Cpu) : Prop :=
  t.ms = none ∧ t.regs.rsp = a.cpu.regs.rsp + 8 ∧ t.regs.rbx = a.cpu.regs.rbx ∧
  t.regs.rbp = a.cpu.regs.rbp ∧ t.regs.r12 = a.cpu.regs.r12 ∧ t.regs.r13 = a.cpu.regs.r13 ∧
  extraNonvolatiles t = extraNonvolatiles a.cpu ∧ ambient t = ambient a.cpu

def Permitted (a : Invocation os) (es : List Event) : Prop :=
  Safe (reads a.cpu) (writes a.cpu) es ∧
  ∀ e ∈ es, (∀ slot, e.2.1 = some slot → ∀ i < slot.2, a.readable (slot.1 + BitVec.ofNat 64 i)) ∧
    (∀ slot, e.2.2 = some slot → ∀ i < slot.2, a.writable (slot.1 + BitVec.ofNat 64 i))

def registered (os : OS) : Target os.profile where
  Call := Invocation os
  State := Cpu
  Event := Event
  load := Invocation.load
  start := Invocation.cpu
  admitted := Admitted
  inputs := fun a => originalInputs a.cpu
  samePublic := SameInputs
  advance := advance
  pc := fun s => some s.rip
  status := fun s => some s.regs.rax
  output := Output
  abi := Abi
  fetched := fun a => AllFetched a.load.base a.cpu
  scheduled := fun a es => es = timerSchedule a.load.base a.cpu
  permitted := Permitted

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsBaseline : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosBaseline : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.SetLossTimer.RFC9002.X86_64
