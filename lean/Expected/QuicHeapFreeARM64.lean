import Expected.QuicHeapFreeLinked
import Arm64.Trusted.ISA.Semantics

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Quic.HeapAlloc Quic.HeapFree.Registered
open Quic.Put24.Contract (Load Profile)

abbrev reg (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

def bytes (m : Memory) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a)) else 0

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf9400021, 0xb4000721, 0xf941d808, 0xcb08002c, 0xd100418c, 0x8b080008,
   0xf941dc0a, 0xdac0014a, 0xdac0114a, 0x910f200d, 0x8b0c010e, 0xb94001c9,
   0xd280002f, 0x9ac921ef, 0xf941e010, 0xcb0f0210, 0xf901e010, 0xeb0a013f,
   0x54000362, 0xd280002f, 0x9ac921ef, 0xca0f018f, 0x8b0f0110, 0xb9400611,
   0x340002b1, 0xb9400211, 0xeb09023f, 0x54000241, 0xf9400601, 0xf9400a02,
   0xb100045f, 0x54000080, 0x8b020103, 0xf9000461, 0x14000002, 0xf82979a1,
   0xb100043f, 0x54000060, 0x8b010103, 0xf9000862, 0xb900061f, 0xeb0c01ff,
   0x9a8c31ec, 0x91000529, 0x17ffffe5, 0x8b0c010e, 0xb90001c9, 0x52800031,
   0xb90005d1, 0xf86979b1, 0xf90005d1, 0x92800001, 0xf90009c1, 0xb100063f,
   0x54000060, 0x8b110101, 0xf900082c, 0xf82979ac, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def image : List UInt8 := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ m.canExec address 4 = true ∧ m.read32 address = words[i.val]

structure Invocation where
  initial : State
  extent : Nat
  heap : Heap (fun a => bytes initial.mem ((reg initial 0).toNat + a)) extent

def buffers (base : Word) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, reg s 0, reg s 1, s.sp, reg s 30, a.extent⟩

def observe (base : Word) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.read, reg s 1, 8)]
    | 2 => [(.read, reg s 0 + 944, 8)]
    | 6 => [(.read, reg s 0 + 952, 8)]
    | 11 => [(.read, reg s 14, 4)]
    | 14 => [(.read, reg s 0 + 960, 8)]
    | 16 => [(.write, reg s 0 + 960, 8)]
    | 23 => [(.read, reg s 16 + 4, 4)]
    | 25 => [(.read, reg s 16, 4)]
    | 28 => [(.read, reg s 16 + 8, 8)]
    | 29 => [(.read, reg s 16 + 16, 8)]
    | 33 => [(.write, reg s 3 + 8, 8)]
    | 35 => [(.write, reg s 13 + (reg s 9 <<< 3), 8)]
    | 39 => [(.write, reg s 3 + 16, 8)]
    | 40 => [(.write, reg s 16 + 4, 4)]
    | 46 => [(.write, reg s 14, 4)]
    | 48 => [(.write, reg s 14 + 4, 4)]
    | 49 => [(.read, reg s 13 + (reg s 9 <<< 3), 8)]
    | 50 => [(.write, reg s 14 + 8, 8)]
    | 52 => [(.write, reg s 14 + 16, 8)]
    | 56 => [(.write, reg s 1 + 16, 8)]
    | 57 => [(.write, reg s 13 + (reg s 9 <<< 3), 8)]
    | _ => []⟩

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
  offset : validOffset (bytes a.initial.mem) (buffers load.actualEntry a) a.heap
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v w, inside (buffers load.actualEntry a).stateRegion v w ∨
    inside (buffers load.actualEntry a).offsetRegion v w → a.initial.mem.canRead v w = true
  writable : ∀ v w, inside (buffers load.actualEntry a).stateRegion v w → a.initial.mem.canWrite v w = true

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
  heap := fun _ a => a.heap
  statusWord := fun s => reg s 0
  returned := fun load a t => t.pc = returnPC load ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧
    (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r) ∧ t.vregs = a.initial.vregs
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ (List.range words.length).map (fun i => load.actualEntry + BitVec.ofNat 64 (i * 4))
    then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.HeapFree.ARM64
