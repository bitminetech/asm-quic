import Expected.QuicShellSockaddrX86_64
import Expected.QuicShellSockaddrContract

namespace Quic.ShellSockaddr.X86_64

open X86
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

def profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def plan (os : OS) (family : Family) : List Site :=
  [⟨0, 2, .none⟩, ⟨2, 3, .output 0 8⟩, ⟨5, 4, .output 8 8⟩,
      ⟨9, 4, .output 16 8⟩, ⟨13, 4, .output 24 8⟩, ⟨17, 4, .input 8 8⟩,
      ⟨21, 4, .none⟩, ⟨25, 4, .output 2 2⟩, ⟨29, 4, .input 0 8⟩,
      ⟨33, 2, .none⟩] ++
  match os, family with
  | .macos, .ipv4 =>
    [⟨35, 3, .output 0 1⟩, ⟨38, 4, .output 1 1⟩, ⟨42, 3, .input 16 4⟩,
      ⟨45, 3, .output 4 4⟩, ⟨48, 7, .length⟩, ⟨55, 2, .none⟩,
      ⟨57, 1, .stack⟩]
  | .macos, .ipv6 =>
    [⟨58, 3, .output 0 1⟩, ⟨61, 4, .output 1 1⟩, ⟨65, 4, .input 16 8⟩,
      ⟨69, 4, .output 8 8⟩, ⟨73, 4, .input 24 8⟩, ⟨77, 4, .output 16 8⟩,
      ⟨81, 7, .length⟩, ⟨88, 2, .none⟩, ⟨90, 1, .stack⟩]
  | _, .ipv4 =>
    [⟨35, 5, .output 0 2⟩, ⟨40, 3, .input 16 4⟩, ⟨43, 3, .output 4 4⟩,
      ⟨46, 7, .length⟩, ⟨53, 2, .none⟩, ⟨55, 1, .stack⟩]
  | _, .ipv6 =>
    [⟨56, 5, .output 0 2⟩, ⟨61, 4, .input 16 8⟩, ⟨65, 4, .output 8 8⟩,
      ⟨69, 4, .input 24 8⟩, ⟨73, 4, .output 16 8⟩, ⟨77, 7, .length⟩,
      ⟨84, 2, .none⟩, ⟨86, 1, .stack⟩]

structure Invocation where
  cpu : Cpu
  family : Family

def key (os : OS) (l : Load (profile os)) (s : Invocation) : Registered.Public :=
  ⟨l.actualEntry, buffers s.cpu, s.cpu.regs.rsp, s.family, s.cpu.mem.readSize .q s.cpu.regs.rsp⟩

structure Admitted (os : OS) (l : Load (profile os)) (s : Invocation) : Prop where
  placement : Placement l (bytes os).length (key os l s)
  entry : Entry os l.actualEntry s.family s.cpu

  stackNoWrap : s.cpu.regs.rsp.toNat + 8 < 2^64
  canonicalExit : canonical (s.cpu.regs.rsp + 8) = true

def registered (os : OS) : Model (profile os) where
  Initial := Invocation
  Final := Cpu
  os := os
  image := bytes os
  initial := Admitted os
  key := key os
  plan := plan os
  fetched := fun l s => Fetched os l.actualEntry s.cpu
  pc := fun t => some t.rip
  result := fun t => some t.regs.rax
  input := fun s => s.cpu.mem.read
  dest := fun s => (buffers s.cpu).output
  len := fun s => (buffers s.cpu).length
  before := fun s => s.cpu.mem.read
  after := fun t => t.mem.read
  abi := fun _ s t => NormalReturn s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ShellSockaddr.X86_64
