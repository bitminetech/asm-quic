import Expected.QuicRd8Contract
import Requirements.QuicRd8X86_64

namespace Quic.Rd8.X86_64

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : Entry load.actualEntry s
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  stackExtent : (Baseline.Region.mk s.regs.rsp 9).Valid

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := bytes
  admitted := LoadedEntry os
  publicKey := fun load s => ⟨load.actualEntry, input s, availablePtr s, output s, s.regs.rsp,
    load.actualCall + 5, decide (sufficient (available s))⟩
  fetched := fun load => Fetched load.actualEntry
  count := available
  byte := fun s => s.mem.read (input s)
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q (output s)
  status := fun s => some s.regs.rax
  returned := fun load s t => NormalReturn s t ∧ t.rip = load.actualCall + 5

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Rd8.X86_64
