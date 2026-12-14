import Expected.QuicSetLossTimerRFCBaseline
import Expected.QuicSetLossTimerRFCRISCV64First
import Expected.QuicSetLossTimerRFCRISCV64Timing

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

inductive OS where | linux

def OS.profile : OS → Profile
  | .linux => .linuxRV

structure Invocation (os : OS) where
  load : Load os.profile
  cpu : RAMMachine
  conn : Word
  clock : Word
  stack : Word
  mapping : LinuxMapping
  physical : Word → Word
  lease : MemoryLease (stack - 64) conn clock

def Invocation.cfg (a : Invocation os) :=
  inputsAt (fun v => mappedBytes a.mapping v 8) a.conn a.clock

def Invocation.out (a : Invocation os) := a.physical (a.conn + lossTimerOffset)
def Invocation.privateBytes (a : Invocation os) (i : Nat) : Prop :=
  ∃ j < 64, i = (a.physical (a.stack - 64 + BitVec.ofNat 64 j)).toNat

structure Admitted (a : Invocation os) : Prop where
  layout : Geometry a.load a.stack a.conn a.clock
  bound : Binding a.load a.mapping.byteAt a.mapping.executable
  pc : a.cpu.regs.get? .PC = some a.load.base
  sp : a.cpu.regs.get? .x2 = some a.stack
  arg : a.cpu.regs.get? .x10 = some a.conn
  now : a.cpu.regs.get? .x11 = some a.clock
  link : a.cpu.regs.get? .x1 = some a.load.ret
  snapshot : ∀ v ∈ a.clock :: readSlots a.conn,
    OrdinaryRead a.mapping a.cpu v 8 (.Load .Data) ∧ Projects a.mapping a.cpu v (a.physical v)
  timer : OrdinaryWordWrite a.cpu (a.conn + lossTimerOffset) a.out
  contiguous : ∀ i < 8, a.physical (a.conn + lossTimerOffset + BitVec.ofNat 64 i) = a.out + BitVec.ofNat 64 i
  distinct : ∀ r ∈ [Quic.Baseline.Region.mk a.conn Quic.PTOPeriod.connectionSize,
      Quic.Baseline.Region.mk a.clock 8], ∀ v, r.Contains v →
    ¬ a.privateBytes (a.physical v).toNat ∧
      (∀ i < 8, (a.physical v).toNat = ByteAddress a.out i →
        v = a.conn + lossTimerOffset + BitVec.ofNat 64 i)
  access : ∃ platform : ABIExecutionAccess a.load.base a.stack a.conn a.clock a.cfg a.cpu,
    PhysicalAccess platform a.out a.privateBytes

def SameInputs (a b : Invocation os) : Prop :=
  a.cfg = b.cfg ∧ a.load.base = b.load.base ∧ a.stack = b.stack ∧ a.conn = b.conn ∧ a.clock = b.clock

def Output (a : Invocation os) (t : RAMMachine) (v : Word) : Prop :=
  (∀ i < 8, t.mem[(a.physical (a.conn + lossTimerOffset + BitVec.ofNat 64 i)).toNat]? =
    some ((v >>> (8 * i)).setWidth 8)) ∧
  (∀ r ∈ [Quic.Baseline.Region.mk a.conn Quic.PTOPeriod.connectionSize, Quic.Baseline.Region.mk a.clock 8],
    ∀ addr, r.Contains addr → (∀ i < 8, addr ≠ a.conn + lossTimerOffset + BitVec.ofNat 64 i) →
    t.mem[(a.physical addr).toNat]? = a.cpu.mem[(a.physical addr).toNat]?) ∧
  MemoryFrame (fun i => a.privateBytes i ∨ ∃ j < 8, i = ByteAddress a.out j) a.cpu t ∧
  ∃ before, MemoryFrame a.privateBytes a.cpu before ∧ t.mem = (patchWord before a.out v).mem ∧
    ∀ i < 8, before.mem[ByteAddress a.out i]? = a.cpu.mem[ByteAddress a.out i]?

def Abi (a : Invocation os) (t : RAMMachine) : Prop :=
  t.regs.get? .x2 = some a.stack ∧ Unchanged a.cpu t ∧
  ∀ i : Fin 5, readSavedRegister t i = readSavedRegister a.cpu i

def registered (os : OS) : Target os.profile where
  Call := Invocation os
  State := RAMMachine
  Event := Event
  load := Invocation.load
  start := Invocation.cpu
  admitted := Admitted
  inputs := Invocation.cfg
  samePublic := SameInputs
  advance := advance
  pc := fun s => s.regs.get? .PC
  status := fun s => s.regs.get? .x10
  output := Output
  abi := Abi
  fetched := fun a => LinkedFetched a.load.base a.cpu
  scheduled := fun a => TimerSchedule a.load.base (a.stack - 64) a.conn a.clock a.cfg
  permitted := fun a es => ∀ e ∈ es,
    BoundedEvent (a.stack - 64) a.conn a.clock e ∧ AccessWithin a.lease e

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements (registered .linux))

end Quic.SetLossTimer.RFC9002.RISCV64
