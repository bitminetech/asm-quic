import Expected.QuicCopyBaseline
import Expected.QuicCopyX86_64

namespace Quic.Copy.X86_64
open X86 Quic.Copy.Registered
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Loaded (os : OS) (load : Load os.profile) where
  cpu : Cpu
  entry : Entry load.actualEntry cpu

def key {os : OS} {load : Load os.profile} (s : Loaded os load) : Public :=
  ⟨load.actualEntry, s.cpu.regs.rdi, s.cpu.regs.rsi, s.cpu.regs.rdx, s.cpu.regs.rsp,
    continuation load, s.entry.count⟩

def permittedEntry (os : OS) (load : Load os.profile) (s : Sigma (Loaded os)) : Prop :=
  ∃ same : s.1 = load, let image := same ▸ s.2
    load.linkedEntry = linkedEntry os.profile ∧ EntryGeometry os.profile (key image) ∧
      image.cpu.mem.readSize .q image.cpu.regs.rsp = continuation load

def registeredAccess (e : Event) : Registered.Access :=
  ⟨e.fetch.address, e.read.map fun a => (a.address, a.bytes), e.write.map fun a => (a.address, a.bytes)⟩

def traceAt (p : Public) : List Registered.Access :=
  (expectedTrace p.entry p.dst p.src p.countPointer p.stack p.count).map registeredAccess

def ordinary (base : Address) : List Address := [base, address base 3, address base 5, address base 10]

def registered (os : OS) : Model os.profile where
  Initial := Sigma (Loaded os)
  Final := Cpu
  image := image
  entry := permittedEntry os
  key := fun _ s => key s.2
  run := fun _ s events out =>
    events = traceAt (key s.2) ∧
      Executes s.1.actualEntry
        (expectedTrace s.1.actualEntry s.2.cpu.regs.rdi s.2.cpu.regs.rsi
          s.2.cpu.regs.rdx s.2.cpu.regs.rsp s.2.entry.count) s.2.cpu out
  trace := traceAt
  before := fun s => s.2.cpu.mem.read
  after := fun t => t.mem.read
  status := fun t => t.regs.rax
  abi := fun load s t => t.rip = continuation load ∧ t.ms = none ∧ t.regs.rsp = s.2.cpu.regs.rsp + 8
  frame := fun _ s t => ambient t = ambient s.2.cpu ∧
    t.regs = { s.2.cpu.regs with
      rax := 0
      rcx := 0
      rsi := address s.2.cpu.regs.rsi s.2.entry.count
      rdi := address s.2.cpu.regs.rdi s.2.entry.count
      rsp := s.2.cpu.regs.rsp + 8 }
  bound := fun n => n + 4
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.Copy.X86_64
