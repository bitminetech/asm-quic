import Models.QuicSigalgsOkARM64

namespace Quic.SigalgsOk.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def span (s : State) := s.readReg64 .x0
def count (s : State) := s.readReg64 .x1
def output (s : State) := s.readReg64 .x2
def extent (s : State) := (s.mem.read64 (count s)).toNat

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, span s, count s, output s, s.sp, callReturn l, extent s,
    slice s.mem.read8 (span s) (extent s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ ∃ c, l.linkedCall = linkedCall os.profile c
  callerBytes : LoadedCaller l s.mem.read8
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  countReadable : s.mem.canRead (count s) 8 = true
  spanReadable : ∀ j, j < extent s → s.mem.canRead (address (span s) j) 1 = true
  outputWritable : s.mem.canWrite (output s) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 116).Contains (callReturn l)

def event (p : Public) (i : Nat) (r w : Option (Address × Nat) := none) : Access :=
  ⟨site p.entry i, 4, r, w⟩

def sites (p : Public) (indices : List Nat) : List Access :=
  indices.map (fun i => event p i)

def readAt (p : Public) (i off : Nat) : Access :=
  event p i (some (address p.span off, 1)) none

def store (p : Public) : List Access :=
  [event p 26 none (some (p.output, 8)), event p 27, event p 28]

def scanTrace (p : Public) (off : Nat) : List UInt8 → List Access
  | hi :: lo :: rest =>
    event p 15 :: readAt p 16 off :: readAt p 17 (off + 1) ::
      sites p [18, 19] ++
      (if hi == 4 then sites p [20, 21] else []) ++
      (if hi == 4 && lo == 3 then event p 25 :: store p
       else sites p [22, 23] ++
        if rest.isEmpty then event p 24 :: store p else scanTrace p (off + 2) rest)
  | _ => store p

def trace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) none :: sites p [1, 2, 3] ++
  if p.extent < 4 then store p else
    sites p [4, 5, 6] ++ if 65535 < p.extent then store p else
      event p 7 :: if p.extent % 2 ≠ 0 then store p else
        readAt p 8 0 :: readAt p 9 1 :: sites p [10, 11, 12, 13, 14] ++
          match p.bytes with
          | hi :: lo :: rest =>
            if uint16 hi lo = rest.length then scanTrace p 2 rest else store p
          | _ => store p

def ordinary (base : Address) : List Address := (List.range 29).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 7#5 →
    t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.pc = callReturn l ∧
    ∀ e ∈ events, e.pc ≠ callReturn l
  trace := trace
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := span
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  bound := fun n => 28 + 9 * (n / 2)
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.SigalgsOk.ARM64
