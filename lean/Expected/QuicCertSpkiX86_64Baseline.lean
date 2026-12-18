import Models.QuicCertSpkiX86_64

namespace Quic.CertSpki.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def extent (s : Cpu) : BitVec 64 := s.mem.readSize .q s.regs.rsi

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, callReturn l,
    (extent s).toNat, slice s.mem.read s.regs.rdi (extent s).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  codeCanonical : ∀ i, i ∈ offsets → X86.canonical (address l.actualEntry i) = true
  returnOutside : ¬ (region l.actualEntry 110).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .wrongLength =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (71, .none), (75, .none),
     (104, .output), (107, .none), (109, .returnWord)]
  | .p256Head =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (11, .none), (21, .oid 0 8),
     (24, .none), (104, .output), (107, .none), (109, .returnWord)]
  | .p256Oid =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (11, .none), (21, .oid 0 8),
     (24, .none), (26, .none), (36, .oid 8 8), (40, .none), (104, .output), (107, .none),
     (109, .returnWord)]
  | .p256Curve =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (11, .none), (21, .oid 0 8),
     (24, .none), (26, .none), (36, .oid 8 8), (40, .none), (42, .none), (52, .oid 16 8),
     (56, .none), (104, .output), (107, .none), (109, .returnWord)]
  | .p256Tail =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (11, .none), (21, .oid 0 8),
     (24, .none), (26, .none), (36, .oid 8 8), (40, .none), (42, .none), (52, .oid 16 8),
     (56, .none), (58, .oid 24 1), (62, .none), (104, .output), (107, .none), (109, .returnWord)]
  | .p256 =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (11, .none), (21, .oid 0 8),
     (24, .none), (26, .none), (36, .oid 8 8), (40, .none), (42, .none), (52, .oid 16 8),
     (56, .none), (58, .oid 24 1), (62, .none), (64, .none), (69, .none), (104, .output),
     (107, .none), (109, .returnWord)]
  | .edHead =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (71, .none), (75, .none),
     (77, .none), (87, .oid 0 8), (90, .none), (104, .output), (107, .none), (109, .returnWord)]
  | .edTail =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (71, .none), (75, .none),
     (77, .none), (87, .oid 0 8), (90, .none), (92, .oid 8 2), (97, .none), (104, .output),
     (107, .none), (109, .returnWord)]
  | .ed =>
    [(0, .count), (3, .none), (5, .none), (9, .none), (71, .none), (75, .none),
     (77, .none), (87, .oid 0 8), (90, .none), (92, .oid 8 2), (97, .none), (99, .none),
     (104, .output), (107, .none), (109, .returnWord)]

def trace (p : Public) : List Access :=
  (traceSites (route p.bytes)).map (observedAt p)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.rip = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read
  word := fun s => s.mem.readSize .q
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = callReturn l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t
  permissions := fun _ _ => True
  bound := fun _ => 20
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.CertSpki.X86_64
