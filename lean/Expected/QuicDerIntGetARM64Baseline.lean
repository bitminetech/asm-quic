import Models.QuicDerIntGetARM64

namespace Quic.DerIntGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  let input := s.readReg64 .x0
  let bounds := s.readReg64 .x1
  let count := (s.mem.read64 bounds).toNat
  ⟨l.actualEntry, input, bounds, s.readReg64 .x2, s.readReg64 .x3, s.sp, callReturn l,
    count, (s.mem.read64 (address bounds 8)).toNat, (s.mem.read64 (address bounds 16)).toNat,
    (s.mem.read64 (address bounds 24)).toNat, slice s.mem.read8 input count⟩

structure Guest where
  state : State
  extents : Extents

structure Loaded (os : OS) (l : Load os.profile) (g : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile image.length (key (os := os) l g.state) g.extents
  pc : g.state.pc = l.actualEntry
  live : g.state.status = .Running
  imageLoaded : HasImage l.actualEntry g.state.mem
  inputReadable : ∀ j < g.extents.input, g.state.mem.canRead (address (g.state.readReg64 .x0) j) 1 = true
  boundsReadable : ∀ j < 4, g.state.mem.canRead (address (g.state.readReg64 .x1) (8*j)) 8 = true
  nextWritable : 8 ≤ g.extents.next → g.state.mem.canWrite (g.state.readReg64 .x2) 8 = true
  magnitudeWritable : ∀ j < g.extents.magnitude, g.state.mem.canWrite (address (g.state.readReg64 .x3) j) 1 = true
  stackAligned : g.state.sp.toNat % 16 = 0
  link : g.state.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : g.state.mem.canExec (callReturn l) 4 = true

def ordinary (base : Address) : List Address := (List.range words.length).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ∉ ([0, 3, 8, 9, 10, 11] : List (BitVec 5)) → t.regs.read i = s.regs.read i) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := image
  entry := Loaded os
  key := fun l g => key (os := os) l g.state
  run := fun l s events t => Executes l.actualEntry events s.state t.state ∧
    t.state.pc = callReturn l ∧ (∀ e ∈ events, e.pc ≠ callReturn l) ∧ t.extents = s.extents
  before := fun s => s.state.mem.read8
  word := fun s => s.state.mem.read64
  status := fun s => s.state.readReg64 .x0
  abi := fun l s t => t.state.pc = callReturn l ∧ t.state.status = .Running ∧ Frame s.state t.state
  permissions := fun s t => t.extents = s.extents ∧ ∀ a, t.state.mem.perm a = s.state.mem.perm a
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerIntGet.ARM64
