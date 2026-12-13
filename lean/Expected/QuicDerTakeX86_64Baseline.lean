import Models.QuicDerTakeX86_64

namespace Quic.DerTake.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def extent (s : Cpu) : BitVec 64 := s.mem.readSize .q s.regs.rdx

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, s.regs.rdi, s.regs.rdx, s.regs.rsi, UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi), s.regs.rcx, s.regs.rsp, callReturn l,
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
  returnOutside : ¬ (region l.actualEntry 176).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .emptyHeader =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (170, .none), (175, .returnWord)]
  | .zeroTag =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (170, .none), (175, .returnWord)]
  | .highTag =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (170, .none), (175, .returnWord)]
  | .tagMismatch =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0),
     (23, .none), (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (170, .none), (175, .returnWord)]
  | .badLength =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (77, .none), (84, .none), (170, .none), (175, .returnWord)]
  | .short false =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (147, .none),
     (151, .none), (154, .none), (170, .none), (175, .returnWord)]
  | .short true =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (147, .none),
     (151, .none), (154, .none), (156, .output 0), (159, .output 1), (163, .output 2),
     (167, .none), (169, .returnWord)]
  | .missingOne =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (121, .none), (125, .none), (170, .none), (175, .returnWord)]
  | .nonminimalOne =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (121, .none), (125, .none), (127, .der 2), (132, .none),
     (139, .none), (170, .none), (175, .returnWord)]
  | .longOne false =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (121, .none), (125, .none), (127, .der 2), (132, .none),
     (139, .none), (141, .none), (147, .none), (151, .none), (154, .none),
     (170, .none), (175, .returnWord)]
  | .longOne true =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (121, .none), (125, .none), (127, .der 2), (132, .none),
     (139, .none), (141, .none), (147, .none), (151, .none), (154, .none),
     (156, .output 0), (159, .output 1), (163, .output 2), (167, .none), (169, .returnWord)]
  | .missingTwo =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (77, .none), (84, .none), (86, .none), (90, .none),
     (170, .none), (175, .returnWord)]
  | .leadingZero =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (77, .none), (84, .none), (86, .none), (90, .none),
     (92, .der 2), (97, .none), (100, .none), (170, .none), (175, .returnWord)]
  | .longTwo false =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (77, .none), (84, .none), (86, .none), (90, .none),
     (92, .der 2), (97, .none), (100, .none), (102, .none), (106, .der 3),
     (110, .none), (113, .none), (119, .none), (147, .none), (151, .none),
     (154, .none), (170, .none), (175, .returnWord)]
  | .longTwo true =>
    [(0, .none), (3, .count), (6, .none), (9, .none), (13, .none), (19, .der 0), (23, .none),
     (26, .none), (32, .none), (35, .none), (38, .none), (41, .none),
     (43, .tag), (46, .none), (48, .der 1), (53, .none), (59, .none), (66, .none), (68, .none),
     (75, .none), (77, .none), (84, .none), (86, .none), (90, .none),
     (92, .der 2), (97, .none), (100, .none), (102, .none), (106, .der 3),
     (110, .none), (113, .none), (119, .none), (147, .none), (151, .none),
     (154, .none), (156, .output 0), (159, .output 1), (163, .output 2), (167, .none),
     (169, .returnWord)]

def trace (p : Public) : List Access :=
  (traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)).map (observedAt p)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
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
  bound := fun _ => 48
  ordinary := ordinary

  safe := Safe os.profile

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerTake.X86_64
