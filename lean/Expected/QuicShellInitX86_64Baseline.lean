import Expected.QuicShellInitX86_64
import Expected.QuicShellInitContract

namespace Quic.ShellInit.X86_64

open Quic.ShellSockaddr (Address TraceEvent OS)
open X86

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

structure Invocation where
  cpu : Cpu
  extent : Nat

def key (os : OS) (l : Load (profile os)) (s : Invocation) : Registered.Public :=
  ⟨l.actualEntry, s.cpu.regs.rdi, s.cpu.regs.rsp, s.extent, s.cpu.mem.readSize .q s.cpu.regs.rsp⟩

structure Admitted (os : OS) (l : Load (profile os)) (s : Invocation) : Prop where
  placement : Placement l (bytes os).length (key os l s)
  entry : Entry os l.actualEntry s.extent s.cpu

def registered (os : OS) : Model (profile os) where
  Initial := Invocation
  Final := Cpu
  os := os
  image := bytes os
  initial := Admitted os
  key := key os
  plan := plan
  fetched := fun l s => Fetched os l.actualEntry s.cpu
  pc := fun t => some t.rip
  result := fun t => some t.regs.rax
  dest := fun s => s.cpu.regs.rdi
  scratch := fun s => s.cpu.regs.rsp
  before := fun s => s.cpu.mem.read
  after := fun t => t.mem.read
  abi := fun _ s t => NormalReturn s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ShellInit.X86_64
