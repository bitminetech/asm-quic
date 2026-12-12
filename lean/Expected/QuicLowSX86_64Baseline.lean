import Models.QuicLowSX86_64

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, s.regs.rdi, s.regs.rsp, callReturn l, snapshot s.mem.read s.regs.rdi⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall = linkedCall os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  codeCanonical : ∀ i, i ∈ offsets → X86.canonical (address l.actualEntry i) = true

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.rip = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  before := fun s => s.mem.read
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = callReturn l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t
  permissions := fun _ _ => True
  bound := encodings.length
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.LowS.X86_64
