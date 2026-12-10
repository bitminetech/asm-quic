import Expected.QuicVlenContract
import Requirements.QuicVlenARM64

namespace Quic.Vlen.ARM64

open Arm64 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  link : s.readReg64 .lr = load.actualCall + 4
  callExtent : (Baseline.Region.mk load.actualCall 8).Valid
  executableCall : s.mem.canExec load.actualCall 4 = true
  executableContinuation : s.mem.canExec (load.actualCall + 4) 4 = true
  protectedCall : (Baseline.Region.mk (s.readReg64 .x1) 8).Disjoint ⟨load.actualCall, 8⟩

def retiredPCs (trace : List Observation) : List (BitVec 64) :=
  trace.filterMap fun
    | .fetch address => some address
    | _ => none

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := imageBytes
  admitted := LoadedEntry os
  publicKey := fun load s => ⟨⟨load.actualEntry, s.readReg64 .x0, s.readReg64 .x1, s.sp,
    load.actualCall + 4⟩, selectedWidth (s.mem.read64 (s.readReg64 .x0))⟩
  fetched := fun load s pcs t => ∃ trace, final load.actualEntry s = some (t, trace) ∧
    pcs = retiredPCs trace
  value := fun s => s.mem.read64 (s.readReg64 .x0)
  bound := fun entry => entry.core.valueBound
  memory := State.mem
  store := fun s => s.mem.write64 (s.readReg64 .x1)
  outputBytes := fun s t i => some (t.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i))
  status := fun s => some (s.readReg64 .x0)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    t.trace = s.trace ∧ (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → t.regs.read i = s.regs.read i)

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Vlen.ARM64
