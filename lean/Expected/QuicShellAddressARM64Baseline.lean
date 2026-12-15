import Expected.QuicShellAddressARM64
import Expected.QuicShellAddressContract

namespace Quic.ShellAddress.ARM64

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult
open Arm64 hiding TraceEvent

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

def profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def serialized (os : OS) : List UInt8 :=
  (words os).flatMap fun w => (List.range 4).map fun i =>
    UInt8.ofBitVec (w.extractLsb' (8*i) 8)

def plan (os : OS) (family : Family) : List Site :=
  [⟨0, 4, .output 16 16⟩, ⟨4, 4, .input 2 2⟩, ⟨8, 4, .none⟩,
      ⟨12, 4, .output 8 8⟩, ⟨16, 4, .input (familyOffset os) (familyWidth os)⟩, ⟨20, 4, .none⟩,
      ⟨24, 4, .none⟩] ++
  match family with
  | .ipv4 =>
    [⟨28, 4, .none⟩, ⟨32, 4, .output 0 8⟩, ⟨36, 4, .input 4 4⟩,
      ⟨40, 4, .output 16 4⟩, ⟨44, 4, .none⟩, ⟨48, 4, .none⟩]
  | .ipv6 =>
    [⟨52, 4, .none⟩, ⟨56, 4, .output 0 8⟩, ⟨60, 4, .input 8 8⟩,
      ⟨64, 4, .input 16 8⟩, ⟨68, 4, .output 16 16⟩, ⟨72, 4, .none⟩,
      ⟨76, 4, .none⟩]

structure Invocation where
  cpu : State
  family : Family

def key (os : OS) (l : Load (profile os)) (s : Invocation) : Registered.Public :=
  ⟨l.actualEntry, buffers s.cpu, s.cpu.sp, s.family, s.cpu.readReg64 .lr⟩

structure Admitted (os : OS) (l : Load (profile os)) (s : Invocation) : Prop where
  placement : Placement l (serialized os).length (key os l s)
  entry : Entry os l.actualEntry s.family s.cpu

def registered (os : OS) : Model (profile os) where
  Initial := Invocation
  Final := State
  os := os
  image := serialized os
  initial := Admitted os
  key := key os
  plan := plan os
  fetched := fun l s => Fetched (program os l.actualEntry) s.cpu
  pc := fun t => some t.pc
  result := fun t => some (t.readReg64 .x0)
  input := fun s => s.cpu.mem.read8
  dest := fun s => (buffers s.cpu).output
  before := fun s => s.cpu.mem.read8
  after := fun t => t.mem.read8
  abi := fun _ s t => NormalReturn s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ShellAddress.ARM64
