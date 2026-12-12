import Models.QuicPbKeyARM64

namespace Quic.PbKey.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def status (s : State) := s.readReg64 .x0
def count (s : State) := s.readReg64 .x1
def output (s : State) := s.readReg64 .x2
def extent (s : State) := (s.mem.read64 (count s)).toNat

def input (s : State) : List UInt8 :=
  slice s.mem.read8 (status s) (extent s)

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, status s, count s, output s, s.sp, callReturn l, extent s,
    slice s.mem.read8 (status s) (min (extent s) 4)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall = linkedCall os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  countReadable : s.mem.canRead (count s) 8 = true
  spanReadable : ∀ j, j < (s.mem.read64 (count s)).toNat →
    s.mem.canRead (address (status s) j) 1 = true
  outputWritable : ∀ j < 3, s.mem.canWrite (address (output s) (8 * j)) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 104).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .short =>
    [(0, .count), (4, .none), (8, .none), (96, .none), (100, .none)]
  | .typeTag =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (96, .none), (100, .none)]
  | .typeVarint =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (24, .header 1), (28, .none), (32, .none), (96, .none), (100, .none)]
  | .dataTag =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (24, .header 1), (28, .none), (32, .none), (36, .header 2), (40, .none), (44, .none),
     (96, .none), (100, .none)]
  | .dataVarint =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (24, .header 1), (28, .none), (32, .none), (36, .header 2), (40, .none), (44, .none),
     (48, .header 3), (52, .none), (56, .none), (96, .none), (100, .none)]
  | .dataExtent =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (24, .header 1), (28, .none), (32, .none), (36, .header 2), (40, .none), (44, .none),
     (48, .header 3), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (96, .none), (100, .none)]
  | .accepted =>
    [(0, .count), (4, .none), (8, .none), (12, .header 0), (16, .none), (20, .none),
     (24, .header 1), (28, .none), (32, .none), (36, .header 2), (40, .none), (44, .none),
     (48, .header 3), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .output 0), (76, .none), (80, .output 1), (84, .output 2), (88, .none), (92, .none)]

def trace (p : Public) : List Access := (traceSites p.route).map (observedAt p)

def ordinary (base : Address) : List Address := (List.range 26).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  input := input
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.pc = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := status
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  bound := fun _ => 24
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.PbKey.ARM64
