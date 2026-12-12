import Expected.QuicAllocSlotLinked
import Models.QuicAllocSlotARM64

namespace Quic.AllocSlot.ARM64

open Arm64 Quic.Baseline Quic.AllocSlot.Registered
open Quic.Put24.Contract (Load Profile)

abbrev reg (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

def bytes (m : Memory) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a)) else 0

def key (base : Word) (s : State) : Public :=
  publicKey base (reg s 0) (reg s 1) (reg s 2) (reg s 3) s.sp (reg s 30) (bytes s.mem)

def observe (base : Word) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => some (.read, reg s 1, 8)
    | 1 => some (.read, reg s 2, 8)
    | 4 => some (.read, reg s 4 + 4, 4)
    | 9 => some (.read, reg s 4, 4)
    | 11 => some (.write, reg s 4, 4)
    | 13 => some (.write, reg s 4 + 4, 4)
    | 15 => some (.write, reg s 4 + reg s 2, 8)
    | 19 => some (.write, reg s 3, 8)
    | _ => none⟩

inductive Steps (base : Word) : List Event → State → State → Prop where
  | nil (s : State) : Steps base [] s s
  | next {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program base) s u)
      (tail : Steps base events u t) :
      Steps base (observe base i.val s :: events) s t

def event (p : Public) (i : Nat) (data : Option (Access × Word × Nat) := none) : Event :=
  ⟨p.entry + BitVec.ofNat 64 (4 * i), 4, data⟩

def skipTrace (p : Public) (index : Nat) : List Event :=
  [event p 3, event p 4 (some (.read, p.table + BitVec.ofNat 64 (index * p.stride) + 4, 4)),
    event p 5, event p 6, event p 7, event p 8]

def zeroTrace (p : Public) (slot : Word) (wordIndex : Nat) : List Event :=
  [event p 14, event p 15 (some (.write, slot + BitVec.ofNat 64 (8 * wordIndex), 8)),
    event p 16, event p 17]

def successTrace (p : Public) (offset : Nat) : List Event :=
  let slot := p.table + BitVec.ofNat 64 offset
  [event p 3, event p 4 (some (.read, slot + 4, 4)), event p 5,
    event p 9 (some (.read, slot, 4)), event p 10, event p 11 (some (.write, slot, 4)),
    event p 12, event p 13 (some (.write, slot + 4, 4))] ++
  ((List.range (p.stride / 8 - 1)).reverse.flatMap (fun i => zeroTrace p slot (i + 1))) ++
  [event p 18, event p 19 (some (.write, p.output, 8)), event p 20, event p 21]

def scanTrace (p : Public) (index : Nat) : Nat → List Event
  | 0 => []
  | n+1 => skipTrace p index ++ scanTrace p (index+1) n

def trace (p : Public) : List Event :=
  [event p 0 (some (.read, p.countPtr, 8)), event p 1 (some (.read, p.stridePtr, 8)), event p 2] ++
  scanTrace p 0 ((p.selected.map (· / p.stride)).getD p.count) ++
  match p.selected with
  | none => [event p 3, event p 22, event p 23]
  | some offset => successTrace p offset

structure LoadedEntry {profile : Profile} (load : Load profile) (s : State) : Prop where
  pc : s.pc = load.actualEntry
  live : s.status = .Running
  image : HasImage load.actualEntry s.mem
  linked : Linked load (key load.actualEntry s) s.mem.read8
  leases : Leases (key load.actualEntry s) ARM64.image.length 0
  stackAligned : s.sp.toNat % 16 = 0
  countRead : s.mem.canRead (reg s 1) 8 = true
  strideRead : s.mem.canRead (reg s 2) 8 = true
  tableRead : ∀ a w, RegionFits (key load.actualEntry s).tableRegion a w → s.mem.canRead a w = true
  tableWrite : ∀ a w, RegionFits (key load.actualEntry s).tableRegion a w → s.mem.canWrite a w = true
  outputWrite : s.mem.canWrite (reg s 3) 8 = true

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def registered (os : OS) : Model os.profile where
  Initial := State
  Final := State
  image := image
  stackBytes := 0
  entry := LoadedEntry
  run := fun load s events t => Steps load.actualEntry events s t ∧ t.pc = returnPC load
  publicKey := fun load s => key load.actualEntry s
  trace := trace
  before := fun s => bytes s.mem
  after := fun s => bytes s.mem
  statusWord := fun s => reg s 0
  returned := fun load s t => t.pc = returnPC load ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ r : BitVec 5, 6 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧ t.vregs = s.vregs
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ (List.range words.length).map (fun i => load.actualEntry + BitVec.ofNat 64 (i * 4))
    then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.AllocSlot.ARM64
