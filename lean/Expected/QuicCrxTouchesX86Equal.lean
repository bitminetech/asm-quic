import Expected.QuicCrxTouchesBaseline
import Models.QuicCrxTouchesX86_64

namespace Quic.CrxTouches.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Profile Load Event)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def key {p : Profile} (load : Load p) (s : Cpu) : Public :=
  ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, load.actualEntry, returnPC load⟩

def observe (s : Cpu) (i : Instr) (site : Nat) : Obs :=
  ⟨⟨.fetch, s.rip, i.len⟩, (match site with
    | 0 => [⟨.read, s.regs.rdi, 8⟩]
    | 3 => [⟨.read, s.regs.rsi, 8⟩]
    | 6 => [⟨.read, s.regs.rsi + 8, 8⟩]
    | 28 => [⟨.read, s.regs.rdi - 16, 8⟩]
    | 34 => [⟨.read, s.regs.rdi - 8, 8⟩]
    | 42 => [⟨.write, s.regs.rdx, 8⟩]
    | 47 => [⟨.read, s.regs.rsp, 8⟩]
    | _ => []), []⟩

def transition (base : Val) (s : Cpu) (o : Obs) (t : Cpu) : Prop :=
  ∃ site ∈ sites, ∃ i : Instr, s.rip = addr base site ∧
    o = observe s i site ∧ s.ms = none ∧ fetch base s = some i ∧ t = step i s

structure Admitted (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  linked : Linked os.profile load s.mem.read
  pc : s.rip = load.actualEntry
  live : s.ms = none
  image : HasImage load.actualEntry s.mem
  continuation : s.mem.readSize .q s.regs.rsp = returnPC load
  canonicalLoop : canonical (addr load.actualEntry 16) = true
  canonicalExit : canonical (addr load.actualEntry 42) = true
  canonicalReturn : canonical (returnPC load) = true

def registered (os : OS) : Model os.profile where
  Invocation := Cpu
  State := Cpu
  image := image
  key := key
  initial := id
  admitted := Admitted os
  step := fun load _ => transition load.actualEntry
  before := fun s => s.mem.read
  after := fun _ t => t.mem.read
  complete := fun load _ t => t.rip = returnPC load
  abi := fun load s t => t.rip = returnPC load ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15
  status := fun t => t.regs.rax
  bound := 53

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.CrxTouches.X86_64
