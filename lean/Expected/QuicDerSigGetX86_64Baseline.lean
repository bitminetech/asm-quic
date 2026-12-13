import Models.QuicDerSigGetX86_64
import Expected.QuicDerSigGetBaseline
import Expected.QuicDerIntGetX86_64Baseline

namespace Quic.DerSigGet.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.DerIntGet (Access address region slice callReturn)
open Quic.Put24.Contract (Load)

abbrev OS := Quic.DerIntGet.X86_64.OS


structure Invocation where
  cpu : Cpu
  extents : Extents
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  let count := (s.mem.readSize .q s.regs.rsi).toNat
  ⟨l.actualEntry, integerActual l, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx,
    s.regs.rsp, callReturn l, count, (s.mem.readSize .q (address s.regs.rsi 8)).toNat,
    (s.mem.readSize .q (address s.regs.rsi 16)).toNat, slice s.mem.read s.regs.rdi count⟩

structure Loaded (os : OS) (l : Load os.profile) (g : Invocation) : Prop where
  linked : Incoming l
  geometry : Geometry os.profile imageX86_64.length Quic.DerIntGet.X86_64.image.length
    (key (os := os) l g.cpu) g.extents
  pc : g.cpu.rip = l.actualEntry
  live : g.cpu.ms = none
  image : HasImage l.actualEntry g.cpu.mem
  integerImage : Quic.DerIntGet.X86_64.HasImage (integerActual l) g.cpu.mem
  stackAligned : g.cpu.regs.rsp.toNat % 16 = 8
  returnWord : g.cpu.mem.readSize .q g.cpu.regs.rsp = callReturn l
  returnCanonical : canonical (callReturn l) = true
  returnExecutable : g.executable (callReturn l)
  readable : let p := key (os := os) l g.cpu
    ∀ a, (region p.input g.extents.input).Contains a ∨ p.boundsRegion.Contains a ∨
      (p.stack os.profile).Contains a → g.readable a ∧ canonical a = true
  writable : let p := key (os := os) l g.cpu
    ∀ a, (region p.found g.extents.found).Contains a ∨
      (region p.signature g.extents.signature).Contains a ∨ p.stackWritable.Contains a →
      g.writable a ∧ canonical a = true
  executable : ∀ a, (region l.actualEntry imageX86_64.length).Contains a ∨
    (region (integerActual l) Quic.DerIntGet.X86_64.image.length).Contains a →
    g.executable a ∧ canonical a = true

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rsp] →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} = s

def WrapperRun {os : OS} (l : Load os.profile) (es : List Access) (s t : Cpu) : Prop :=
  Executes l.actualEntry (integerActual l) es s t ∧
  ∀ e ∈ es, (region l.actualEntry imageX86_64.length).Contains e.pc

def IntegerRun {os : OS} (l : Load os.profile) (g : Invocation) (site : Nat)
    (es : List Access) (s t : Cpu) : Prop :=
  ∃ inner : Load os.profile, Nested l inner site ∧
    let start : Quic.DerIntGet.X86_64.Guest :=
      ⟨s, ⟨g.extents.input, 8, 32⟩, g.readable, g.writable, g.executable⟩
    let finish := {start with cpu := t}
    Quic.DerIntGet.X86_64.Loaded os inner start ∧
    (Quic.DerIntGet.X86_64.registered os).run inner start es finish

def MappedCalls {os : OS} (l : Load os.profile) (s : Invocation) (es : List Access)
    (t : Invocation) : Prop :=
  WrapperRun (os := os) l es s.cpu t.cpu ∨
  (∃ p r q firstStart firstEnd,
    es = p ++ r ++ q ∧
    WrapperRun (os := os) l p s.cpu firstStart ∧
    IntegerRun (os := os) l s 121 r firstStart firstEnd ∧
    WrapperRun (os := os) l q firstEnd t.cpu) ∨
  (∃ p r q v u firstStart firstEnd secondStart secondEnd,
    es = p ++ r ++ q ++ v ++ u ∧
    WrapperRun (os := os) l p s.cpu firstStart ∧
    IntegerRun (os := os) l s 121 r firstStart firstEnd ∧
    WrapperRun (os := os) l q firstEnd secondStart ∧
    IntegerRun (os := os) l s 163 v secondStart secondEnd ∧
    WrapperRun (os := os) l u secondEnd t.cpu)

def registered (os : OS) : Model os.profile where
  State := Invocation
  image := imageX86_64
  integerImage := Quic.DerIntGet.X86_64.image
  entry := Loaded os
  key := fun l g => key (os := os) l g.cpu
  run := fun l s es t => Executes l.actualEntry (integerActual l) es s.cpu t.cpu ∧
    t.cpu.rip = callReturn l ∧ (∀ e ∈ es, e.pc ≠ callReturn l) ∧ t = {s with cpu := t.cpu}
  byte := fun s => s.cpu.mem.read
  word := fun s => s.cpu.mem.readSize .q
  status := fun s => s.cpu.regs.rax
  abi := fun l s t => t.cpu.rip = callReturn l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu
  permissions := fun s t => t.extents = s.extents ∧ t.readable = s.readable ∧ t.writable = s.writable ∧
    t.executable = s.executable
  mappedCalls := MappedCalls (os := os)
  ordinary := fun p => offsetsX86_64.map (address p.entry) ++
    Quic.DerIntGet.X86_64.ordinary p.integerEntry

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerSigGet.X86_64
