import Expected.QuicCopyBaseline
import Expected.QuicCopyARM64

namespace Quic.Copy.ARM64
open Arm64 Quic.Copy.Registered
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def key {os : OS} (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, getDst s, getSrc s, getCount s, s.sp, continuation load,
    (s.mem.read64 (getCount s)).toNat⟩

structure Loaded (os : OS) (load : Load os.profile) (s : State) : Prop where
  identity : load.linkedEntry = linkedEntry os.profile
  geometry : EntryGeometry os.profile (key (os := os) load s)
  pc : s.pc = load.actualEntry
  live : s.status = .Running
  image : HasImage load.actualEntry s.mem
  countReadable : s.mem.canRead (getCount s) 8 = true
  permissions : ∀ i width, i + width ≤ (s.mem.read64 (getCount s)).toNat →
    s.mem.canRead (address (getSrc s) i) width = true ∧
    s.mem.canWrite (address (getDst s) i) width = true
  stack : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = continuation load

def registeredAccess (e : Event) : Registered.Access := ⟨e.1, e.2.1, e.2.2⟩

def traceAt (p : Public) : List Registered.Access :=
  (expectedTrace p.entry p.dst p.src p.countPointer p.count).map registeredAccess

def ordinary (base : Address) : List Address := (List.range 14).map (site base)

def image : List UInt8 :=
  words.flatMap fun (word : BitVec 32) => (List.range 4).map fun i => UInt8.ofNat ((word.toNat >>> (8 * i)) % 256)

def registered (os : OS) : Model os.profile where
  Initial := State
  Final := State
  image := image
  entry := Loaded os
  key := fun load => key (os := os) load
  run := fun load s events t =>
    events = traceAt (key (os := os) load s) ∧
    Executes load.actualEntry
      (expectedTrace load.actualEntry (getDst s) (getSrc s) (getCount s) (s.mem.read64 (getCount s)).toNat) s t
  trace := traceAt
  before := fun s => s.mem.read8
  after := fun t => t.mem.read8
  status := getDst
  abi := fun l _ t => t.pc = continuation l ∧ t.status = .Running
  frame := fun _ => Frame
  bound := fun n => 5 * n + 6
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.Copy.ARM64
