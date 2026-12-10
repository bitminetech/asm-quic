import Expected.QuicRd8Contract
import Requirements.QuicRd8ARM64

namespace Quic.Rd8.ARM64

open Arm64 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 8).Valid
  executableContinuation : s.mem.canExec (load.actualCall + 4) 4 = true

def imageBytes : List UInt8 := (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := imageBytes
  admitted := LoadedEntry os
  publicKey := fun load s => ⟨load.actualEntry, input s, availablePtr s, output s, s.sp,
    load.actualCall + 4, decide (sufficient (available s))⟩
  fetched := fun load => Fetched (program load.actualEntry)
  count := available
  byte := fun s => s.mem.read8 (input s)
  memory := State.mem
  store := fun s => s.mem.write64 (output s)
  status := fun s => some (input s)
  returned := fun load s t => NormalReturn s t ∧ t.pc = load.actualCall + 4

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Rd8.ARM64
