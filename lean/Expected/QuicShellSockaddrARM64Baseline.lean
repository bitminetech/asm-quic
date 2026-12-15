import Expected.QuicShellSockaddrARM64
import Expected.QuicShellSockaddrContract

namespace Quic.ShellSockaddr.ARM64

open Arm64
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
  [⟨0, 4, .output 0 16⟩, ⟨4, 4, .output 16 16⟩, ⟨8, 4, .input 8 8⟩,
      ⟨12, 4, .none⟩, ⟨16, 4, .output 2 2⟩, ⟨20, 4, .input 0 8⟩,
      ⟨24, 4, .none⟩, ⟨28, 4, .none⟩] ++
  match os, family with
  | .macos, .ipv4 =>
    [⟨32, 4, .none⟩, ⟨36, 4, .output 0 1⟩, ⟨40, 4, .none⟩,
      ⟨44, 4, .output 1 1⟩, ⟨48, 4, .input 16 4⟩, ⟨52, 4, .output 4 4⟩,
      ⟨56, 4, .none⟩, ⟨60, 4, .length⟩, ⟨64, 4, .none⟩,
      ⟨68, 4, .none⟩]
  | .macos, .ipv6 =>
    [⟨72, 4, .none⟩, ⟨76, 4, .output 0 1⟩, ⟨80, 4, .none⟩,
      ⟨84, 4, .output 1 1⟩, ⟨88, 4, .input 16 8⟩, ⟨92, 4, .input 24 8⟩,
      ⟨96, 4, .output 8 8⟩, ⟨100, 4, .output 16 8⟩, ⟨104, 4, .none⟩,
      ⟨108, 4, .length⟩, ⟨112, 4, .none⟩, ⟨116, 4, .none⟩]
  | _, .ipv4 =>
    [⟨32, 4, .none⟩, ⟨36, 4, .output 0 2⟩, ⟨40, 4, .input 16 4⟩,
      ⟨44, 4, .output 4 4⟩, ⟨48, 4, .none⟩, ⟨52, 4, .length⟩,
      ⟨56, 4, .none⟩, ⟨60, 4, .none⟩]
  | _, .ipv6 =>
    [⟨64, 4, .none⟩, ⟨68, 4, .output 0 2⟩, ⟨72, 4, .input 16 8⟩,
      ⟨76, 4, .input 24 8⟩, ⟨80, 4, .output 8 8⟩, ⟨84, 4, .output 16 8⟩,
      ⟨88, 4, .none⟩, ⟨92, 4, .length⟩, ⟨96, 4, .none⟩,
      ⟨100, 4, .none⟩]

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
  len := fun s => (buffers s.cpu).length
  before := fun s => s.cpu.mem.read8
  after := fun t => t.mem.read8
  abi := fun _ s t => NormalReturn s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ShellSockaddr.ARM64
