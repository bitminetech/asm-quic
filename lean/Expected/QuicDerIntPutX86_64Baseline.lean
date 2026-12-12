import Models.QuicDerIntPutX86_64

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  let input := slice s.mem.read s.regs.rdi 32
  ⟨l.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, callReturn l,
    skipped input, padded input⟩

structure Guest where
  cpu : Cpu
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

structure Loaded (os : OS) (l : Load os.profile) (g : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l g.cpu)
  pc : g.cpu.rip = l.actualEntry
  live : g.cpu.ms = none
  image : HasImage l.actualEntry g.cpu.mem
  stackAligned : g.cpu.regs.rsp.toNat % 16 = 8
  returnWord : g.cpu.mem.readSize .q g.cpu.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  sourceRAM : ∀ i < 32, g.readable (address g.cpu.regs.rdi i)
  destinationRAM : ∀ i < 35, g.writable (address g.cpu.regs.rsi i)
  lengthRAM : ∀ i < 8, g.writable (address g.cpu.regs.rdx i)
  stackRAM : ∀ i < 8, g.readable (address g.cpu.regs.rsp i)
  codeRAM : ∀ i < X86_64.image.length, g.executable (address l.actualEntry i)
  returnRAM : g.executable (callReturn l)
  canonicalAddresses :
    (∀ i < 32, X86.canonical (address g.cpu.regs.rdi i) = true) ∧
    (∀ i < 35, X86.canonical (address g.cpu.regs.rsi i) = true) ∧
    (∀ i < 8, X86.canonical (address g.cpu.regs.rdx i) = true) ∧
    (∀ i < 8, X86.canonical (address g.cpu.regs.rsp i) = true) ∧
    (∀ i < X86_64.image.length, X86.canonical (address l.actualEntry i) = true)
  returnOutside : ¬ (region l.actualEntry 95).Contains (callReturn l)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → r ≠ .r9 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := image
  entry := Loaded os
  key := fun l s => key (os := os) l s.cpu
  run := fun l s events t => Executes l.actualEntry events s.cpu t.cpu ∧
    t.cpu.rip = callReturn l ∧ (∀ e ∈ events, e.pc ≠ callReturn l) ∧
    t = { s with cpu := t.cpu }
  before := fun s => s.cpu.mem.read
  word := fun s => s.cpu.mem.readSize .q
  status := fun s => s.cpu.regs.rax
  abi := fun l s t => t.cpu.rip = callReturn l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu
  permissions := fun s t => t.readable = s.readable ∧ t.writable = s.writable ∧
    t.executable = s.executable
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerIntPut.X86_64
