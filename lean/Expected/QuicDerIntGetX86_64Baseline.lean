import Models.QuicDerIntGetX86_64

namespace Quic.DerIntGet.X86_64

open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  let bounds := s.regs.rsi
  let count := (s.mem.readSize .q bounds).toNat
  ⟨l.actualEntry, s.regs.rdi, bounds, s.regs.rdx, s.regs.rcx, s.regs.rsp, callReturn l, count,
    (s.mem.readSize .q (address bounds 8)).toNat, (s.mem.readSize .q (address bounds 16)).toNat,
    (s.mem.readSize .q (address bounds 24)).toNat, slice s.mem.read s.regs.rdi count⟩

structure Guest where
  cpu : Cpu
  extents : Extents
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

structure Loaded (os : OS) (l : Load os.profile) (g : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile image.length (key (os := os) l g.cpu) g.extents
  pc : g.cpu.rip = l.actualEntry
  live : g.cpu.ms = none
  imageLoaded : HasImage l.actualEntry g.cpu.mem
  stackAligned : g.cpu.regs.rsp.toNat % 16 = 8
  returnWord : g.cpu.mem.readSize .q g.cpu.regs.rsp = callReturn l
  canonicalReturn : canonical (callReturn l) = true
  inputRAM : ∀ i < g.extents.input, g.readable (address g.cpu.regs.rdi i)
  boundsRAM : ∀ i < 32, g.readable (address g.cpu.regs.rsi i)
  nextRAM : ∀ i < g.extents.next, g.writable (address g.cpu.regs.rdx i)
  magnitudeRAM : ∀ i < g.extents.magnitude, g.writable (address g.cpu.regs.rcx i)
  stackRAM : ∀ i < 8, g.readable (address g.cpu.regs.rsp i)
  codeRAM : ∀ i < image.length, g.executable (address l.actualEntry i)
  returnRAM : g.executable (callReturn l)
  canonicalAddresses :
    (∀ i < g.extents.input, canonical (address g.cpu.regs.rdi i) = true) ∧
    (∀ i < 32, canonical (address g.cpu.regs.rsi i) = true) ∧
    (∀ i < g.extents.next, canonical (address g.cpu.regs.rdx i) = true) ∧
    (∀ i < g.extents.magnitude, canonical (address g.cpu.regs.rcx i) = true) ∧
    (∀ i < 8, canonical (address g.cpu.regs.rsp i) = true) ∧
    (∀ i < image.length, canonical (address l.actualEntry i) = true)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdi, .r8, .r9, .r10, .r11, .rsp] → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := image
  entry := Loaded os
  key := fun l s => key (os := os) l s.cpu
  run := fun l s events t => Executes l.actualEntry events s.cpu t.cpu ∧
    t.cpu.rip = callReturn l ∧ (∀ e ∈ events, e.pc ≠ callReturn l) ∧ t = {s with cpu := t.cpu}
  before := fun s => s.cpu.mem.read
  word := fun s => s.cpu.mem.readSize .q
  status := fun s => s.cpu.regs.rax
  abi := fun l s t => t.cpu.rip = callReturn l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu
  permissions := fun s t => t.extents = s.extents ∧ t.readable = s.readable ∧ t.writable = s.writable ∧
    t.executable = s.executable
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerIntGet.X86_64
