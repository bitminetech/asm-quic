import Models.QuicDerNextARM64

namespace Quic.DerNext.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def input (s : State) := s.readReg64 .x0
def count (s : State) := s.readReg64 .x1
def output (s : State) := s.readReg64 .x2
def accum (s : State) := s.readReg64 .x3

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, input s, count s, output s, s.sp, callReturn l,
    slice s.mem.read8 (input s) (s.mem.read64 (count s)).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = address (linkedEntry os.profile) 8 ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  countReadable : s.mem.canRead (count s) 8 = true
  spanReadable : ∀ j, j < (s.mem.read64 (count s)).toNat →
    s.mem.canRead (address (input s) j) 1 = true
  outputWritable : ∀ j < 3, s.mem.canWrite (address (output s) (8 * j)) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 160).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .emptyHeader =>
    [(0, .count), (4, .none), (8, .none), (152, .none), (156, .none)]
  | .zeroTag =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (152, .none), (156, .none)]
  | .highTag =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (152, .none), (156, .none)]
  | .badLength =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (152, .none), (156, .none)]
  | .short false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (120, .none), (124, .none), (128, .none),
     (152, .none), (156, .none)]
  | .short true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (120, .none), (124, .none), (128, .none),
     (132, .output 0), (136, .output 1), (140, .output 2), (144, .none), (148, .none)]
  | .missingOne =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (96, .none),
     (100, .none), (152, .none), (156, .none)]
  | .nonminimalOne =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (96, .none),
     (100, .none), (104, .der 2), (108, .none), (112, .none), (152, .none),
     (156, .none)]
  | .longOne false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (96, .none),
     (100, .none), (104, .der 2), (108, .none), (112, .none), (116, .none),
     (120, .none), (124, .none), (128, .none), (152, .none), (156, .none)]
  | .longOne true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (96, .none),
     (100, .none), (104, .der 2), (108, .none), (112, .none), (116, .none),
     (120, .none), (124, .none), (128, .none), (132, .output 0), (136, .output 1),
     (140, .output 2), (144, .none), (148, .none)]
  | .missingTwo =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (152, .none), (156, .none)]
  | .leadingZero =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (152, .none), (156, .none)]
  | .longTwo false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (80, .der 3), (84, .none), (88, .none), (92, .none), (120, .none),
     (124, .none), (128, .none), (152, .none), (156, .none)]
  | .longTwo true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (80, .der 3), (84, .none), (88, .none), (92, .none), (120, .none),
     (124, .none), (128, .none), (132, .output 0), (136, .output 1), (140, .output 2),
     (144, .none), (148, .none)]

def trace (p : Public) : List Access :=
  (traceSites (route ⟨p.bytes.toArray⟩)).map (observedAt p)

def ordinary (base : Address) : List Address := (List.range 40).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.pc = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := input
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  bound := fun _ => 42
  ordinary := ordinary
  safe := Safe os.profile

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerNext.ARM64
