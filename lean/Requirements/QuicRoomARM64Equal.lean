import Expected.QuicRoomContract
import Models.QuicRoomARM64

namespace Quic.Room.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def size (s : State) := s.mem.read64 (s.readReg64 .x0)
def count (s : State) := s.mem.read64 (s.readReg64 .x0 + 16)
def reserve (s : State) := s.mem.read64 (s.readReg64 .x1)

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  image : HasImage load.actualEntry s.mem
  running : s.status = .Running
  pc : s.pc = load.actualEntry
  header : 24 ≤ (size s).toNat
  packed : (count s).toNat ≤ (size s).toNat - 24
  offset : s.mem.read64 (s.readReg64 .x0 + 8) = 24
  link : s.readReg64 .lr = load.actualCall + 4
  actionsAligned : (s.readReg64 .x0).toNat % 8 = 0
  reserveAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  actionsExtent : (Region.mk (s.readReg64 .x0) 24).Valid
  reserveExtent : (Region.mk (s.readReg64 .x1) 8).Valid
  outputExtent : (Region.mk (s.readReg64 .x2) 8).Valid
  codeExtent : (Region.mk load.actualEntry imageBytes.length).Valid
  readSize : s.mem.canRead (s.readReg64 .x0) 8 = true
  readCount : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  readReserve : s.mem.canRead (s.readReg64 .x1) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  outputActions : (Region.mk (s.readReg64 .x2) 8).Disjoint ⟨s.readReg64 .x0, 24⟩
  outputReserve : (Region.mk (s.readReg64 .x2) 8).Disjoint ⟨s.readReg64 .x1, 8⟩
  outputCode : ∀ i j, i < imageBytes.length → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 j
  outputCaller : (Region.mk (s.readReg64 .x2) 8).Disjoint ⟨load.actualCall, 8⟩

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := imageBytes
  admitted := Entry os
  publicKey := fun load s =>
    ⟨load.actualEntry, s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.sp, load.actualCall + 4⟩
  fetched := fun load s events t => CountedSteps (program load.actualEntry) 10 s t ∧
    events = trace load.actualEntry s
  fetches := fun _ events => events.map fun e => ⟨.fetch, e.1, 4⟩
  size := size
  count := count
  reserve := reserve
  memory := State.mem
  store := fun s => s.mem.write64 (s.readReg64 .x2)
  outputByte := fun s t i => some (t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i))
  status := fun s => some (s.readReg64 .x0)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧
    t.status = .Running ∧ ambient t = ambient s ∧
    ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → t.regs.read i = s.regs.read i

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Room.ARM64
