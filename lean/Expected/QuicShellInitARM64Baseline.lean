import Expected.QuicShellInitARM64
import Expected.QuicShellInitContract

namespace Quic.ShellInit.ARM64

open Quic.ShellSockaddr (Address TraceEvent OS)
open Arm64 hiding TraceEvent

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

structure Invocation where
  cpu : State
  extent : Nat

def key (os : OS) (l : Load (profile os)) (s : Invocation) : Registered.Public :=
  ⟨l.actualEntry, s.cpu.readReg64 .x0, s.cpu.sp, s.extent, s.cpu.readReg64 .lr⟩

structure Admitted (os : OS) (l : Load (profile os)) (s : Invocation) : Prop where
  placement : Placement l (serialized os).length (key os l s)
  entry : Entry os l.actualEntry s.extent s.cpu

def registered (os : OS) : Model (profile os) where
  Initial := Invocation
  Final := State
  os := os
  image := serialized os
  initial := Admitted os
  key := key os
  plan := plan
  fetched := fun l s => Fetched (program os l.actualEntry) s.cpu
  pc := fun t => some t.pc
  result := fun t => some (t.readReg64 .x0)
  dest := fun s => s.cpu.readReg64 .x0
  scratch := fun s => s.cpu.sp - 96
  before := fun s => s.cpu.mem.read8
  after := fun t => t.mem.read8
  abi := fun _ s t => NormalReturn s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ShellInit.ARM64
