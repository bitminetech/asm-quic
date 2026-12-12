import Expected.QuicAllocSlotLinked
import Models.QuicAllocSlotX86_64

namespace Quic.AllocSlot.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

def bytes (m : Mem) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) else 0

def key (base : Val) (s : Cpu) : Public :=
  publicKey base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.rsp
    (s.mem.readSize .q s.regs.rsp) (bytes s.mem)

def width (off : Nat) : Nat :=
  (((sites ++ [image.length]).find? (off < ·)).getD off) - off

def observe (base : Val) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 0 => some (.read, s.regs.rsi, 8)
    | 3 => some (.read, s.regs.rdx, 8)
    | 14 => some (.read, s.regs.r8 + 4, 4)
    | 29 => some (.read, s.regs.r8, 4)
    | 34 => some (.write, s.regs.r8, 4)
    | 37 => some (.write, s.regs.r8 + 4, 4)
    | 49 => some (.write, s.regs.r8 + s.regs.rdx, 8)
    | 66 => some (.write, s.regs.rcx, 8)
    | 71 | 77 => some (.read, s.regs.rsp, 8)
    | _ => none⟩

inductive Steps (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Steps base [] s s
  | next {s t : Cpu} {off : Nat} {ins : Instr} {tail : List Event}
      (site : off ∈ sites) (pc : s.rip = addr base off) (live : s.ms = none)
      (fetched : fetch base s = some ins) (rest : Steps base tail (step ins s) t) :
      Steps base (observe base off s :: tail) s t

def event (p : Public) (off : Nat) (data : Option (Access × Val × Nat) := none) : Event :=
  ⟨addr p.entry off, width off, data⟩

def skipTrace (p : Public) (index : Nat) : List Event :=
  [event p 9, event p 12,
    event p 14 (some (.read, p.table + BitVec.ofNat 64 (index * p.stride) + 4, 4)),
    event p 19, event p 21, event p 24, event p 27]

def zeroTrace (p : Public) (slot : Val) (wordIndex : Nat) : List Event :=
  [event p 45, event p 49 (some (.write, slot + BitVec.ofNat 64 (8 * wordIndex), 8)),
    event p 57, event p 61]

def successTrace (p : Public) (offset : Nat) : List Event :=
  let slot := p.table + BitVec.ofNat 64 offset
  [event p 9, event p 12, event p 14 (some (.read, slot+4, 4)), event p 19,
    event p 29 (some (.read, slot, 4)), event p 32, event p 34 (some (.write, slot, 4)),
    event p 37 (some (.write, slot+4, 4))] ++
  ((List.range (p.stride / 8 - 1)).reverse.flatMap (fun i => zeroTrace p slot (i+1))) ++
  [event p 63, event p 66 (some (.write, p.output, 8)), event p 69,
    event p 71 (some (.read, p.stack, 8))]

def scanTrace (p : Public) (index : Nat) : Nat → List Event
  | 0 => []
  | n+1 => skipTrace p index ++ scanTrace p (index+1) n

def trace (p : Public) : List Event :=
  [event p 0 (some (.read, p.countPtr, 8)), event p 3 (some (.read, p.stridePtr, 8)), event p 6] ++
  scanTrace p 0 ((p.selected.map (· / p.stride)).getD p.count) ++
  match p.selected with
  | none => [event p 9, event p 12, event p 72, event p 77 (some (.read, p.stack, 8))]
  | some offset => successTrace p offset

structure LoadedEntry {profile : Profile} (load : Load profile) (s : Cpu) : Prop where
  pc : s.rip = load.actualEntry
  live : s.ms = none
  image : HasImage load.actualEntry s.mem
  linked : Linked load (key load.actualEntry s) s.mem.read
  leases : Leases (key load.actualEntry s) X86_64.image.length 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  canonicalCode : ∀ off ∈ sites, canonical (addr load.actualEntry off) = true
  canonicalReturn : canonical (returnPC load) = true

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def preserved (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

def registered (os : OS) : Model os.profile where
  Initial := Cpu
  Final := Cpu
  image := image
  stackBytes := 8
  entry := LoadedEntry
  run := fun load s events t => Steps load.actualEntry events s t ∧ t.rip = returnPC load
  publicKey := fun load s => key load.actualEntry s
  trace := trace
  before := fun s => bytes s.mem
  after := fun s => bytes s.mem
  statusWord := fun s => s.regs.rax
  returned := fun load s t => t.rip = returnPC load ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ r, preserved r → t.regs.get r = s.regs.get r)
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ sites.map (addr load.actualEntry) then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.AllocSlot.X86_64
