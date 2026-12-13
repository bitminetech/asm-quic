import Models.QuicDerNextX86_64

namespace Quic.DerNext.X86_64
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
    slice s.mem.read s.regs.rdi (extent s).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = address (linkedEntry os.profile) 4 ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  codeCanonical : ∀ i, i ∈ offsets → X86.canonical (address l.actualEntry i) = true
  returnOutside : ¬ (region l.actualEntry 165).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .emptyHeader =>
    [(0, .count), (3, .none), (7, .none), (159, .none), (164, .returnWord)]
  | .zeroTag =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (159, .none), (164, .returnWord)]
  | .highTag =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (159, .none), (164, .returnWord)]
  | .badLength =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (66, .none), (73, .none), (159, .none), (164, .returnWord)]
  | .short false =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (136, .none),
     (140, .none), (143, .none), (159, .none), (164, .returnWord)]
  | .short true =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (136, .none),
     (140, .none), (143, .none), (145, .output 0), (148, .output 1), (152, .output 2),
     (156, .none), (158, .returnWord)]
  | .missingOne =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (110, .none), (114, .none), (159, .none), (164, .returnWord)]
  | .nonminimalOne =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (110, .none), (114, .none), (116, .der 2), (121, .none),
     (128, .none), (159, .none), (164, .returnWord)]
  | .longOne false =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (110, .none), (114, .none), (116, .der 2), (121, .none),
     (128, .none), (130, .none), (136, .none), (140, .none), (143, .none),
     (159, .none), (164, .returnWord)]
  | .longOne true =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (110, .none), (114, .none), (116, .der 2), (121, .none),
     (128, .none), (130, .none), (136, .none), (140, .none), (143, .none),
     (145, .output 0), (148, .output 1), (152, .output 2), (156, .none), (158, .returnWord)]
  | .missingTwo =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (66, .none), (73, .none), (75, .none), (79, .none),
     (159, .none), (164, .returnWord)]
  | .leadingZero =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (66, .none), (73, .none), (75, .none), (79, .none),
     (81, .der 2), (86, .none), (89, .none), (159, .none), (164, .returnWord)]
  | .longTwo false =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (66, .none), (73, .none), (75, .none), (79, .none),
     (81, .der 2), (86, .none), (89, .none), (91, .none), (95, .der 3),
     (99, .none), (102, .none), (108, .none), (136, .none), (140, .none),
     (143, .none), (159, .none), (164, .returnWord)]
  | .longTwo true =>
    [(0, .count), (3, .none), (7, .none), (13, .der 0), (17, .none),
     (20, .none), (26, .none), (29, .none), (32, .none), (35, .none),
     (37, .der 1), (42, .none), (48, .none), (55, .none), (57, .none),
     (64, .none), (66, .none), (73, .none), (75, .none), (79, .none),
     (81, .der 2), (86, .none), (89, .none), (91, .none), (95, .der 3),
     (99, .none), (102, .none), (108, .none), (136, .none), (140, .none),
     (143, .none), (145, .output 0), (148, .output 1), (152, .output 2), (156, .none),
     (158, .returnWord)]

def trace (p : Public) : List Access :=
  (traceSites (route ⟨p.bytes.toArray⟩)).map (observedAt p)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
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
  bound := fun _ => 42
  ordinary := ordinary
  safe := Safe os.profile

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerNext.X86_64
