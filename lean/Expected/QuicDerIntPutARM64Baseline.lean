import Models.QuicDerIntPutARM64

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def src (s : State) := s.readReg64 .x0
def dst (s : State) := s.readReg64 .x1
def written (s : State) := s.readReg64 .x2

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  let input := slice s.mem.read8 (src s) 32
  ⟨l.actualEntry, src s, dst s, written s, s.sp, callReturn l, skipped input, padded input⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  sourceReadable : ∀ j, j < 32 → s.mem.canRead (address (src s) j) 1 = true
  destinationWritable : ∀ j, j < 35 → s.mem.canWrite (address (dst s) j) 1 = true
  writtenWritable : s.mem.canWrite (written s) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 120).Contains (callReturn l)

def ordinary (base : Address) : List Address := (List.range 30).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.pc = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := src
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerIntPut.ARM64
