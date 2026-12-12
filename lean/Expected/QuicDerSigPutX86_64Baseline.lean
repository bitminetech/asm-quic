import Models.QuicDerSigPutX86_64
import Expected.QuicDerIntPutX86_64Baseline

namespace Quic.DerSigPut.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address region slice callReturn)
open Quic.Put24.Contract (Load)

abbrev OS := Quic.DerIntPut.X86_64.OS
abbrev Guest := Quic.DerIntPut.X86_64.Guest

def key {os : OS} (l : Load os.profile) (g : Guest) : Public :=
  let s := g.cpu
  let src := s.regs.rdi
  ⟨l.actualEntry, nestedEntry l, src, s.regs.rsi, s.regs.rdx, s.regs.rsp, callReturn l,
    scalarControl (slice s.mem.read src 32),
    scalarControl (slice s.mem.read (address src 32) 32)⟩

structure Loaded (os : OS) (l : Load os.profile) (g : Guest) : Prop where
  linked : ∃ a b, Linked l a b
  geometry : Geometry os.profile (key (os := os) l g) imageX86_64.length
  pc : g.cpu.rip = l.actualEntry
  live : g.cpu.ms = none
  image : HasImage l.actualEntry g.cpu.mem
  integerImage : Quic.DerIntPut.X86_64.HasImage (nestedEntry l) g.cpu.mem
  stackAligned : g.cpu.regs.rsp.toNat % 16 = 8
  returnWord : g.cpu.mem.readSize .q g.cpu.regs.rsp = callReturn l
  returnCanonical : canonical (callReturn l) = true
  returnExecutable : g.executable (callReturn l)
  readable : ∀ a, (key (os := os) l g).source.Contains a ∨
    ((key (os := os) l g).stack os.profile).Contains a → g.readable a ∧ canonical a = true
  writable : ∀ a, (key (os := os) l g).destination.Contains a ∨
    (key (os := os) l g).writtenWord.Contains a ∨
    ((key (os := os) l g).stackWritable os.profile).Contains a → g.writable a ∧ canonical a = true
  executable : ∀ a, (region l.actualEntry imageX86_64.length).Contains a ∨
    (region (nestedEntry l) Quic.DerIntPut.X86_64.image.length).Contains a →
    g.executable a ∧ canonical a = true

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .rsp] →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def views (s t : Guest) : Prop :=
  t.readable = s.readable ∧ t.writable = s.writable ∧ t.executable = s.executable

def MappedCalls {os : OS} (l : Load os.profile) (s : Guest) (es : List Access) (t : Guest) : Prop :=
  ∃ a b startR endR startS endS first r second encodedS last,
    Linked l a b ∧
    es = first ++ r ++ second ++ encodedS ++ last ∧
    Executes l.actualEntry (nestedEntry l) first s.cpu startR.cpu ∧
    Quic.DerIntPut.X86_64.Loaded os a startR ∧
    (Quic.DerIntPut.X86_64.registered os).run a startR r endR ∧
    Executes l.actualEntry (nestedEntry l) second endR.cpu startS.cpu ∧
    Quic.DerIntPut.X86_64.Loaded os b startS ∧
    (Quic.DerIntPut.X86_64.registered os).run b startS encodedS endS ∧
    Executes l.actualEntry (nestedEntry l) last endS.cpu t.cpu ∧
    views s startR ∧ views s startS

def registered (os : OS) : Model os.profile where
  State := Guest
  image := imageX86_64
  entry := Loaded os
  key := key (os := os)
  run := fun l s es t => Executes l.actualEntry (nestedEntry l) es s.cpu t.cpu ∧
    t.cpu.rip = callReturn l ∧ (∀ e ∈ es, e.pc ≠ callReturn l) ∧
    t = {s with cpu := t.cpu}
  before := fun s => s.cpu.mem.read
  word := fun s => s.cpu.mem.readSize .q
  status := fun s => s.cpu.regs.rax
  abi := fun l s t => t.cpu.rip = callReturn l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu
  permissions := views
  exactTrace := traceX86
  mappedCalls := MappedCalls (os := os)
  ordinary := fun p => offsetsX86_64.map (address p.entry) ++ Quic.DerIntPut.X86_64.ordinary p.integerEntry

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerSigPut.X86_64
