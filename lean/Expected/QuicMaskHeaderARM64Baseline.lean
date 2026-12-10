import Expected.QuicMaskHeaderContract
import Requirements.QuicMaskHeaderARM64

namespace Quic.MaskHeader.ARM64

open Arm64 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def byteImage : List UInt8 :=
  words.flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat >>> (8 * i))

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  link : ptr s 00 = load.actualCall + 4
  linked : LinkedCall os.profile load s.mem.read8
  callExtentValid : (Baseline.Region.mk load.actualCall (callExtent os.profile)).Valid
  executableCall : s.mem.canExec load.actualCall (callExtent os.profile) = true
  protectedCall : (Baseline.Region.mk (ptr s 0) 8).Disjoint ⟨load.actualCall, callExtent os.profile⟩

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := byteImage
  admitted := LoadedEntry os
  publicKey := fun load s => ⟨load.actualEntry, ptr s 0, ptr s 1, ptr s 2, s.sp, load.actualCall + 4⟩
  fetched := fun load s events t => Fetched (program load.actualEntry) s events t ∧ events.length = 17
  input := fun s => ⟨wordAt s 0, wordAt s 1, wordAt s 2⟩
  memory := State.mem
  store := fun s => s.mem.write64 (ptr s 0)
  outputBytes := fun s t i => some (t.mem.read8 (ptr s 0 + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ ptr s 0 + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (ptr s 0)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ r : BitVec 5, (0 < r.toNat ∧ r.toNat ≤ 8) ∨ 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.MaskHeader.ARM64
