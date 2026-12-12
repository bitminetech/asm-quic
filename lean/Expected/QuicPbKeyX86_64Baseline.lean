import Models.QuicPbKeyX86_64

namespace Quic.PbKey.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def extent (s : Cpu) : BitVec 64 := s.mem.readSize .q s.regs.rsi

def input (s : Cpu) : List UInt8 := slice s.mem.read s.regs.rdi (extent s).toNat

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, callReturn l,
    (extent s).toNat, slice s.mem.read s.regs.rdi (min (extent s).toNat 4)⟩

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
  dataCanonical : ∀ a, (region s.regs.rdi (extent s).toNat).Contains a ∨
    (region s.regs.rsi 8).Contains a ∨ (region s.regs.rdx 24).Contains a ∨
    (region s.regs.rsp 8).Contains a → X86.canonical a = true
  returnOutside : ¬ (region l.actualEntry 85).Contains (callReturn l)

def traceSites : Route → List (Nat × Location)
  | .short =>
    [(0, .count), (3, .none), (7, .none), (79, .none), (84, .returnWord)]
  | .typeTag =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (79, .none), (84, .returnWord)]
  | .typeVarint =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (17, .header 1), (21, .none), (27, .none), (79, .none), (84, .returnWord)]
  | .dataTag =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (17, .header 1), (21, .none), (27, .none), (29, .header 2), (33, .none), (36, .none),
     (79, .none), (84, .returnWord)]
  | .dataVarint =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (17, .header 1), (21, .none), (27, .none), (29, .header 2), (33, .none), (36, .none),
     (38, .header 3), (43, .none), (50, .none), (79, .none), (84, .returnWord)]
  | .dataExtent =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (17, .header 1), (21, .none), (27, .none), (29, .header 2), (33, .none), (36, .none),
     (38, .header 3), (43, .none), (50, .none), (52, .none), (56, .none), (59, .none),
     (79, .none), (84, .returnWord)]
  | .accepted =>
    [(0, .count), (3, .none), (7, .none), (9, .header 0), (12, .none), (15, .none),
     (17, .header 1), (21, .none), (27, .none), (29, .header 2), (33, .none), (36, .none),
     (38, .header 3), (43, .none), (50, .none), (52, .none), (56, .none), (59, .none),
     (61, .output 0), (64, .output 1), (72, .output 2), (76, .none), (78, .returnWord)]

def trace (p : Public) : List Access := (traceSites p.route).map (observedAt p)

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .r8 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  input := input
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.rip = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read
  word := fun s => s.mem.readSize .q
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = callReturn l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t
  permissions := fun _ _ => True
  bound := fun _ => 23
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.PbKey.X86_64
