import Models.QuicLowSARM64

namespace Quic.LowS.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def input (s : State) := s.readReg64 .x0

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, input s, s.sp, callReturn l, snapshot s.mem.read8 (input s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall = linkedCall os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  readable : ∀ i < 4, s.mem.canRead (address (input s) (8 * i)) 8 = true
  writable : ∀ i < 4, s.mem.canWrite (address (input s) (8 * i)) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 → i ≠ 9#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s trace t => Executes l.actualEntry trace s t ∧
    t.pc = callReturn l ∧ (∀ e ∈ trace, e.pc ≠ callReturn l)
  before := fun s => s.mem.read8
  status := input
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  bound := words.length
  ordinary := fun base => (List.range words.length).map (site base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.LowS.ARM64
