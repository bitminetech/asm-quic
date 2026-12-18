import Models.QuicCertSpkiARM64

namespace Quic.CertSpki.ARM64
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
    (s.mem.read64 (count s)).toNat, slice s.mem.read8 (input s) (s.mem.read64 (count s)).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  countReadable : s.mem.canRead (count s) 8 = true
  spanReadable : ∀ j w, j + w ≤ (s.mem.read64 (count s)).toNat →
    s.mem.canRead (address (input s) j) w = true
  outputWritable : s.mem.canWrite (output s) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 184).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .wrongLength =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (120, .none), (124, .none),
     (172, .output), (176, .none), (180, .none)]
  | .p256Head =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (172, .output),
     (176, .none), (180, .none)]
  | .p256Oid =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .oid 8 8),
     (48, .none), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (172, .output), (176, .none), (180, .none)]
  | .p256Curve =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .oid 8 8),
     (48, .none), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .oid 16 8), (76, .none), (80, .none), (84, .none), (88, .none), (92, .none),
     (96, .none), (172, .output), (176, .none), (180, .none)]
  | .p256Tail =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .oid 8 8),
     (48, .none), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .oid 16 8), (76, .none), (80, .none), (84, .none), (88, .none), (92, .none),
     (96, .none), (100, .oid 24 1), (104, .none), (108, .none), (172, .output), (176, .none),
     (180, .none)]
  | .p256 =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .oid 8 8),
     (48, .none), (52, .none), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .oid 16 8), (76, .none), (80, .none), (84, .none), (88, .none), (92, .none),
     (96, .none), (100, .oid 24 1), (104, .none), (108, .none), (112, .none), (116, .none),
     (172, .output), (176, .none), (180, .none)]
  | .edHead =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (120, .none), (124, .none),
     (128, .oid 0 8), (132, .none), (136, .none), (140, .none), (144, .none), (148, .none),
     (152, .none), (172, .output), (176, .none), (180, .none)]
  | .edTail =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (120, .none), (124, .none),
     (128, .oid 0 8), (132, .none), (136, .none), (140, .none), (144, .none), (148, .none),
     (152, .none), (156, .oid 8 2), (160, .none), (164, .none), (172, .output), (176, .none),
     (180, .none)]
  | .ed =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (120, .none), (124, .none),
     (128, .oid 0 8), (132, .none), (136, .none), (140, .none), (144, .none), (148, .none),
     (152, .none), (156, .oid 8 2), (160, .none), (164, .none), (168, .none), (172, .output),
     (176, .none), (180, .none)]

def trace (p : Public) : List Access :=
  (traceSites (route p.bytes)).map (observedAt p)

def ordinary (base : Address) : List Address := (List.range 46).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → t.regs.read i = s.regs.read i) ∧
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
  bound := fun _ => 33
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.CertSpki.ARM64
