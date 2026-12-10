import Expected.QuicRecordAtContract
import Requirements.QuicRecordAtARM64Equal

namespace Quic.RecordAt.ARM64

open Arm64 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def inputWords (s : State) : Input :=
  ⟨s.mem.read64 (s.readReg64 (.gpr 0) + 0x890), s.mem.read64 (s.readReg64 (.gpr 0) + 0x898),
    s.mem.read64 (s.readReg64 (.gpr 0) + 0x8a0), s.mem.read64 (s.readReg64 (.gpr 1))⟩

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : EqualEntry load.actualEntry s
  position : Position (inputWords s)
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  linked : LinkedCall os.profile load s.mem.read8
  continuationExtent : (Baseline.Region.mk load.actualCall 8).Valid
  executableCall : s.mem.canExec load.actualCall 4 = true
  executableContinuation : s.mem.canExec (load.actualCall + 4) 4 = true
  protectedCall : (Baseline.Region.mk (s.readReg64 (.gpr 2)) 8).Disjoint ⟨load.actualCall, 8⟩

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := imageBytes
  admitted := LoadedEntry os
  publicKey := fun load s => ⟨load.actualEntry, s.readReg64 (.gpr 0), s.readReg64 (.gpr 1),
    s.readReg64 (.gpr 2), s.sp, load.actualCall + 4⟩
  fetched := fun load s events t => CountedSteps (program load.actualEntry) 12 s t ∧
    events = modeledTrace load.actualEntry s
  input := inputWords
  memory := State.mem
  store := fun s => s.mem.write64 (s.readReg64 (.gpr 2))
  outputBytes := fun s t i => some (t.mem.read8 (s.readReg64 (.gpr 2) + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.readReg64 (.gpr 2) + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (s.readReg64 (.gpr 0))
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.RecordAt.ARM64
