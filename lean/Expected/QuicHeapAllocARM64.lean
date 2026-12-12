import Expected.QuicHeapAllocLinked
import Arm64.Trusted.ISA.Semantics

namespace Quic.HeapAlloc.ARM64

open Arm64 Quic.Baseline Quic.HeapAlloc.Registered
open Quic.Put24.Contract (Load Profile)

abbrev reg (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

def bytes (m : Memory) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a)) else 0

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf941dc08, 0xf9400021, 0xd1004109, 0xeb09003f, 0x54000648, 0x91004021,
   0xd28000c9, 0xd280080a, 0xeb01015f, 0x54000082, 0x8b0a014a, 0x91000529,
   0x17fffffc, 0xaa0903eb, 0x910f200c, 0x9280000d, 0xf869798e, 0xeb0d01df,
   0x540000c1, 0xeb08015f, 0x54000440, 0x8b0a014a, 0x91000529, 0x17fffff9,
   0xf941d808, 0x8b080008, 0x8b0e0101, 0xf940042f, 0xf829798f, 0xeb0d01ff,
   0x54000060, 0x8b0f010f, 0xf90009ed, 0xeb0b013f, 0x54000180, 0xd1000529,
   0xd341fd4a, 0x8b0a01cf, 0x8b0f0110, 0xb9000209, 0x52800031, 0xb9000611,
   0xf900060d, 0xf9000a0d, 0xf829798f, 0x17fffff4, 0xb900002b, 0xb900043f,
   0xf941e009, 0x8b0a0129, 0xf901e009, 0xcb000021, 0x91004021, 0x14000002,
   0xd2800001, 0xf9000041, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def image : List UInt8 := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ m.canExec address 4 = true ∧ m.read32 address = words[i.val]

structure Invocation where
  initial : State
  extent : Nat

def buffers (base : Word) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, reg s 0, reg s 1, reg s 2, s.sp, reg s 30, a.extent⟩

def observe (base : Word) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => some (.read, reg s 0 + 952, 8)
    | 1 => some (.read, reg s 1, 8)
    | 16 => some (.read, reg s 12 + (reg s 9 <<< 3), 8)
    | 24 => some (.read, reg s 0 + 944, 8)
    | 27 => some (.read, reg s 1 + 8, 8)
    | 28 => some (.write, reg s 12 + (reg s 9 <<< 3), 8)
    | 32 => some (.write, reg s 15 + 16, 8)
    | 39 => some (.write, reg s 16, 4)
    | 41 => some (.write, reg s 16 + 4, 4)
    | 42 => some (.write, reg s 16 + 8, 8)
    | 43 => some (.write, reg s 16 + 16, 8)
    | 44 => some (.write, reg s 12 + (reg s 9 <<< 3), 8)
    | 46 => some (.write, reg s 1, 4)
    | 47 => some (.write, reg s 1 + 4, 4)
    | 48 => some (.read, reg s 0 + 960, 8)
    | 50 => some (.write, reg s 0 + 960, 8)
    | 55 => some (.write, reg s 2, 8)
    | _ => none⟩

inductive Steps (base : Word) : List Event → State → State → Prop where
  | nil (s : State) : Steps base [] s s
  | next {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program base) s u)
      (tail : Steps base events u t) :
      Steps base (observe base i.val s :: events) s t

structure LoadedEntry {profile : Profile} (load : Load profile) (a : Invocation) : Prop where
  pc : a.initial.pc = load.actualEntry
  live : a.initial.status = .Running
  image : HasImage load.actualEntry a.initial.mem
  linked : Linked load (buffers load.actualEntry a) a.initial.mem.read8
  leases : Leases (buffers load.actualEntry a) ARM64.image.length 0
  heap : Nonempty (Heap (stateBytes (bytes a.initial.mem) (buffers load.actualEntry a))
    (buffers load.actualEntry a).extent)
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v w, inside (buffers load.actualEntry a).stateRegion v w ∨
    inside (buffers load.actualEntry a).requestRegion v w → a.initial.mem.canRead v w = true
  writable : ∀ v w, inside (buffers load.actualEntry a).stateRegion v w ∨
    inside (buffers load.actualEntry a).payloadRegion v w → a.initial.mem.canWrite v w = true

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def registered (os : OS) : Model os.profile where
  Initial := Invocation
  Final := State
  image := image
  stackBytes := 0
  entry := LoadedEntry
  run := fun load a events t => Steps load.actualEntry events a.initial t ∧ t.pc = returnPC load
  buffers := fun load s => buffers load.actualEntry s
  before := fun a => bytes a.initial.mem
  after := fun s => bytes s.mem
  statusWord := fun s => reg s 0
  returned := fun load a t => t.pc = returnPC load ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧
    (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r) ∧ t.vregs = a.initial.vregs
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ (List.range words.length).map (fun i => load.actualEntry + BitVec.ofNat 64 (i * 4))
    then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.HeapAlloc.ARM64
