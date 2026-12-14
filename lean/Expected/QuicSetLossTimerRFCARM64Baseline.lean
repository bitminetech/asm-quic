import Expected.QuicSetLossTimerRFCBaseline
import Expected.QuicSetLossTimerRFCARM64Return

namespace Quic.SetLossTimer.RFC9002.ARM64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open Arm64
open Quic.SetLossTimer.ARM64 (Event)
open Quic.PTOPeriod.ARM64 (ptr)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure Invocation (os : OS) where
  load : Load os.profile
  cpu : State
  lease : MemoryLease (frame cpu) (ptr cpu 0) (ptr cpu 1)

def Invocation.cfg (a : Invocation os) := inputsAt a.cpu.mem.read64 (ptr a.cpu 0) (ptr a.cpu 1)

structure Admitted (a : Invocation os) : Prop where
  layout : Geometry a.load a.cpu.sp (ptr a.cpu 0) (ptr a.cpu 1)
  bound : Binding a.load a.cpu.mem.read8 (fun v => a.cpu.mem.canExec v 1 = true)
  link : ptr a.cpu 30 = a.load.ret
  initial : TimerExecutionEntry a.load.base a.cpu

def SameInputs (a b : Invocation os) : Prop :=
  a.cfg = b.cfg ∧ a.load.base = b.load.base ∧ a.cpu.sp = b.cpu.sp ∧
  ptr a.cpu 0 = ptr b.cpu 0 ∧ ptr a.cpu 1 = ptr b.cpu 1

def Output (a : Invocation os) (t : State) (v : Word) : Prop :=
  let timer := ptr a.cpu 0 + lossTimerOffset
  t.mem.read64 timer = v ∧
  (∀ addr, outsideBytes (frame a.cpu) addr 80 → outsideBytes timer addr 8 →
    t.mem.cells addr = a.cpu.mem.cells addr) ∧
  (∀ i < 8, t.mem.cells (ptr a.cpu 1 + BitVec.ofNat 64 i) = a.cpu.mem.cells (ptr a.cpu 1 + BitVec.ofNat 64 i)) ∧
  ∃ m : Memory, t.mem = m.write64 timer v ∧
    (∀ addr, outsideBytes (frame a.cpu) addr 80 → m.cells addr = a.cpu.mem.cells addr) ∧
    (∀ i < 8, m.cells (timer + BitVec.ofNat 64 i) = a.cpu.mem.cells (timer + BitVec.ofNat 64 i))

def Abi (a : Invocation os) (t : State) : Prop :=
  t.sp = a.cpu.sp ∧ t.status = .Running ∧ passive t = passive a.cpu ∧
  ptr t 19 = ptr a.cpu 19 ∧ ptr t 20 = ptr a.cpu 20 ∧ ptr t 21 = ptr a.cpu 21 ∧
  ptr t 22 = ptr a.cpu 22 ∧ ptr t 29 = ptr a.cpu 29 ∧ ptr t 30 = ptr a.cpu 30

def registered (os : OS) : Target os.profile where
  Call := Invocation os
  State := State
  Event := Event
  load := Invocation.load
  start := Invocation.cpu
  admitted := Admitted
  inputs := Invocation.cfg
  samePublic := SameInputs
  advance := fun _ => advance
  pc := fun s => some s.pc
  status := fun s => some (ptr s 0)
  output := Output
  abi := Abi
  fetched := fun a => LinkedFetched a.load.base a.cpu
  scheduled := fun a es => es = beforeCommit a.load.base a.cpu ++ commitTail a.load.base a.cpu
  permitted := fun a es => ∀ e ∈ es,
    BoundedEvent (frame a.cpu) (ptr a.cpu 0) (ptr a.cpu 1) e ∧ AccessWithin a.lease e

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsBaseline : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosBaseline : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.SetLossTimer.RFC9002.ARM64
