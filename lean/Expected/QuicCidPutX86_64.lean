import Models.QuicCidPutX86_64

namespace Quic.CidPut.X86_64

open X86 Contract Quic.Baseline
open Quic.Copy (address)
open Quic.Put24.Contract (Profile Load)

inductive OS where
  | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def key {os : OS} (load : Load os.profile) (s : Cpu) : Public :=
  ⟨load.actualEntry, s.regs.rdx, s.regs.rdi, s.regs.rsi, s.regs.rsp,
    continuation load, (s.mem.readSize .q s.regs.rsi).toNat⟩

structure State where
  cpu : Cpu
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

structure Entry {os : OS} (load : Load os.profile) (state : State) : Prop where
  rip : state.cpu.rip = load.actualEntry
  running : state.cpu.ms = none
  direction : state.cpu.flags.df = false
  loaded : HasImage load.actualEntry state.cpu.mem
  geometry : EntryGeometry os.profile (key load state.cpu)
  stackAlignment : state.cpu.regs.rsp.toNat % 16 = 8
  stackAdvance : state.cpu.regs.rsp.toNat + 8 < 2^64
  link : state.cpu.mem.readSize .q state.cpu.regs.rsp = continuation load
  continuationCanonical : canonical (continuation load) = true
  sourceRAM : ∀ i, i < (key load state.cpu).count → state.readable (address state.cpu.regs.rdi i)
  countRAM : ∀ i, i < 8 → state.readable (address state.cpu.regs.rsi i)
  stackRAM : ∀ i, i < 8 → state.readable (address state.cpu.regs.rsp i)
  outputRAM : ∀ i, i < 32 → state.writable (address state.cpu.regs.rdx i)
  codeRAM : ∀ i, i < image.length → state.executable (address load.actualEntry i)
  executableContinuation : state.executable (continuation load)
  canonicalAddresses :
    (∀ i, i < (key load state.cpu).count → canonical (address state.cpu.regs.rdi i) = true) ∧
    (∀ i, i < 8 → canonical (address state.cpu.regs.rsi i) = true) ∧
    (∀ i, i < 9 → canonical (address state.cpu.regs.rsp i) = true) ∧
    (∀ i, i < 32 → canonical (address state.cpu.regs.rdx i) = true) ∧
    ∀ i, i < image.length → canonical (address load.actualEntry i) = true

def setupTrace (p : Public) : List Access :=
  [⟨p.entry, 3, some (p.countPointer, 8), none⟩,
   ⟨address p.entry 3, 3, none, some (p.dst, 8)⟩,
   ⟨address p.entry 6, 5, none, none⟩,
   ⟨address p.entry 11, 4, none, some (address p.dst 8, 8)⟩,
   ⟨address p.entry 15, 4, none, some (address p.dst 16, 8)⟩,
   ⟨address p.entry 19, 4, none, some (address p.dst 24, 8)⟩,
   ⟨address p.entry 23, 3, none, none⟩,
   ⟨address p.entry 26, 4, none, none⟩]

def transfer (p : Public) (i : Nat) : Access :=
  ⟨address p.entry 30, 2, some (address p.src i, 1), some (address p.dst (8 + i), 1)⟩

def transfers (p : Public) (first count : Nat) : List Access :=
  (List.range count).map fun i => transfer p (first + i)

def suffix (p : Public) : List Access :=
  [⟨address p.entry 30, 2, none, none⟩, ⟨address p.entry 32, 1, some (p.stack, 8), none⟩]

def trace (p : Public) : List Access := setupTrace p ++ transfers p 0 p.count ++ suffix p

def ambient (s : Cpu) := (s.flags, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

def abi {os : OS} (load : Load os.profile) (s t : Cpu) : Prop :=
  t.rip = continuation load ∧ t.ms = none ∧
  t.regs = { s.regs with
    rax := 0
    rcx := 0
    rsi := address s.regs.rdi (key load s).count
    rdi := address s.regs.rdx (8 + (key load s).count)
    rsp := address s.regs.rsp 8 }

def model (os : OS) : Model os.profile where
  Initial := State
  Final := Cpu
  image := image
  entry := Entry (os := os)
  key := fun load s => key (os := os) load s.cpu
  run := fun load s events => Executes load.actualEntry events s.cpu
  trace := trace
  before := fun s => s.cpu.mem.read
  after := fun s => s.mem.read
  status := fun s => s.regs.rax
  abi := fun load s => abi (os := os) load s.cpu
  frame := fun _ s t => ambient t = ambient s.cpu
  bound := fun n => 10 + n
  ordinary := fun entry => [0,3,6,11,15,19,23,26,30,32].map (address entry)

def LinuxExpected : Prop := Equal (requirements (model .linux))
def WindowsExpected : Prop := Equal (requirements (model .windows))
def MacosExpected : Prop := Equal (requirements (model .macos))

end Quic.CidPut.X86_64
