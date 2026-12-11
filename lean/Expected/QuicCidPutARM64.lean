import Models.QuicCidPutARM64

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address)
open Quic.Put24.Contract (Profile Load)

inductive OS where
  | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def key {os : OS} (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.readReg64 .x2, s.readReg64 .x0, s.readReg64 .x1, s.sp,
    continuation load, (s.mem.read64 (s.readReg64 .x1)).toNat⟩

structure Entry {os : OS} (load : Load os.profile) (s : State) : Prop where
  pc : s.pc = load.actualEntry
  running : s.status = .Running
  loaded : HasImage load.actualEntry s.mem
  geometry : EntryGeometry os.profile (key load s)
  stackAlignment : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = continuation load
  readableCount : s.mem.canRead (s.readReg64 .x1) 8 = true
  readableSource : ∀ i, i < (key load s).count → s.mem.canRead (address (s.readReg64 .x0) i) 1 = true
  writableRecord : ∀ i, i < 32 → s.mem.canWrite (address (s.readReg64 .x2) i) 1 = true
  writableWords : ∀ i, i < 4 → s.mem.canWrite (address (s.readReg64 .x2) (8*i)) 8 = true
  executableContinuation : s.mem.canExec (continuation load) 4 = true
  continuationAligned : (continuation load).toNat % 4 = 0

def setupTrace (p : Public) : List Access :=
  [⟨site p.entry 0, 4, some (p.countPointer, 8), none⟩,
   ⟨site p.entry 1, 4, none, some (p.dst, 8)⟩,
   ⟨site p.entry 2, 4, none, some (address p.dst 8, 8)⟩,
   ⟨site p.entry 3, 4, none, some (address p.dst 16, 8)⟩,
   ⟨site p.entry 4, 4, none, some (address p.dst 24, 8)⟩,
   ⟨site p.entry 5, 4, none, none⟩]

def transfer (p : Public) (i : Nat) : List Access :=
  [⟨site p.entry 6, 4, none, none⟩,
   ⟨site p.entry 7, 4, some (address p.src i, 1), none⟩,
   ⟨site p.entry 8, 4, none, some (address p.dst (8 + i), 1)⟩,
   ⟨site p.entry 9, 4, none, none⟩,
   ⟨site p.entry 10, 4, none, none⟩]

def transfers (p : Public) (first count : Nat) : List Access :=
  (List.range count).flatMap fun i => transfer p (first + i)

def suffix (p : Public) : List Access :=
  [⟨site p.entry 6, 4, none, none⟩, ⟨site p.entry 11, 4, none, none⟩,
   ⟨site p.entry 12, 4, none, none⟩]

def trace (p : Public) : List Access := setupTrace p ++ transfers p 0 p.count ++ suffix p

def ambient (s : State) : State := {s with regs := RegFile.empty, pc := 0, mem := Memory.empty}

def abi {os : OS} (load : Load os.profile) (s t : State) : Prop :=
  t.pc = continuation load ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
  ∀ r, r ≠ 0#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → t.regs.regs r = s.regs.regs r

def model (os : OS) : Model os.profile where
  Initial := State
  Final := State
  image := image
  entry := Entry (os := os)
  key := key (os := os)
  run := fun load s events => Executes load.actualEntry events s
  trace := trace
  before := fun s => s.mem.read8
  after := fun s => s.mem.read8
  status := fun s => s.readReg64 .x0
  abi := abi (os := os)
  frame := fun _ s t => ambient t = ambient s
  bound := fun n => 9 + 5*n
  ordinary := fun entry => (List.range 13).map (site entry)

def LinuxExpected : Prop := Equal (requirements (model .linux))
def WindowsExpected : Prop := Equal (requirements (model .windows))
def MacosExpected : Prop := Equal (requirements (model .macos))

end Quic.CidPut.ARM64
